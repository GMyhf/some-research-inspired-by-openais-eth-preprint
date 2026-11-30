import Paper7.SharedCircuit
import Paper7.DegreeComponent
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-! Actual shared affine-input compilation and binary geometric summation.
All outputs are register references; fan-out never copies a subprogram. -/

namespace Paper7.ArithmeticCompilation

open SharedCircuit
open scoped BigOperators

variable {I R S : Type*}

def reindexGate {n m : ℕ} (f : Fin n → Fin m) : ArithGate I R n → ArithGate I R m
  | .input i => .input i
  | .constant r => .constant r
  | .add i j => .add (f i) (f j)
  | .sub i j => .sub (f i) (f j)
  | .mul i j => .mul (f i) (f j)
  | .oneMinus i => .oneMinus (f i)

structure Shifted (I R : Type*) (n : ℕ) where
  length : ℕ
  body : Program (ArithGate I R) length
  port : Fin n → Fin length

def Shifted.push {n : ℕ} (p : Shifted I R n) (g : ArithGate I R p.length) :
    Shifted I R (n+1) where
  length := p.length+1
  body := .push p.body g
  port := Fin.cases 0 (fun i => (p.port i).succ)

def Shifted.input {n : ℕ} (p : Shifted I R n) (i : I) (c : R) : Shifted I R (n+1) where
  length := p.length+3
  body := .push (.push (.push p.body (.input i)) (.constant c)) (.add 1 0)
  port := Fin.cases 0 (fun j => (p.port j).succ.succ.succ)

def shift (a : I → R) : {n : ℕ} → Program (ArithGate I R) n → Shifted I R n
  | _, .empty => ⟨0,.empty,Fin.elim0⟩
  | _, .push p (.input i) => (shift a p).input i (a i)
  | _, .push p g => (shift a p).push (reindexGate (shift a p).port g)

theorem shift_cost (a : I → R) {n : ℕ} (p : Program (ArithGate I R) n) :
    (shift a p).length ≤ 3*n := by
  induction p with
  | empty => simp [shift]
  | push p g ih => cases g <;> simp only [shift,Shifted.push,Shifted.input] <;> omega

theorem shift_values [Ring R] [Ring S] (f : R →+* S) (a : I → R)
    {n : ℕ} (p : Program (ArithGate I R) n) (x : I → S) (i : Fin n) :
    ((shift a p).body.mapConstants f).values x ((shift a p).port i) =
      (p.mapConstants f).values (fun j => x j+f (a j)) i := by
  induction p with
  | empty => exact i.elim0
  | push p g ih =>
    cases g with
    | input j =>
      refine Fin.cases ?_ (fun k => ih k) i
      rfl
    | constant c =>
      refine Fin.cases ?_ (fun k => ih k) i
      rfl
    | add j k =>
      refine Fin.cases ?_ (fun l => ih l) i
      exact congrArg₂ (·+·) (ih j) (ih k)
    | sub j k =>
      refine Fin.cases ?_ (fun l => ih l) i
      exact congrArg₂ (·-·) (ih j) (ih k)
    | mul j k =>
      refine Fin.cases ?_ (fun l => ih l) i
      exact congrArg₂ (·*·) (ih j) (ih k)
    | oneMinus j =>
      refine Fin.cases ?_ (fun l => ih l) i
      exact congrArg (1-·) (ih j)

theorem formal_eval₂ [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (p : Program (ArithGate I R) n) (x : I → S) (i : Fin n) :
    MvPolynomial.eval₂Hom f x (p.formal.values MvPolynomial.X i) =
      (p.mapConstants f).values x i := by
  induction p with
  | empty => exact i.elim0
  | push p g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    cases g <;>
      simp only [Program.formal,Program.mapConstants,Program.values,Program.run,
        Fin.cases_zero,ArithGate.mapConstants,ArithGate.interpret]
    · simp
    · simp
    · rw [map_add]; exact congrArg₂ (·+·) (ih _) (ih _)
    · rw [map_sub]; exact congrArg₂ (·-·) (ih _) (ih _)
    · rw [map_mul]; exact congrArg₂ (·*·) (ih _) (ih _)
    · rw [map_sub,map_one]; exact congrArg (1-·) (ih _)

theorem shift_formal [CommRing R] (a : I → R)
    {n : ℕ} (p : Program (ArithGate I R) n) (i : Fin n) :
    (shift a p).body.formal.values MvPolynomial.X ((shift a p).port i) =
      DegreeComponent.translate a (p.formal.values MvPolynomial.X i) := by
  rw [show DegreeComponent.translate a =
    MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.X j+MvPolynomial.C (a j)) from rfl]
  rw [formal_eval₂]
  exact shift_values MvPolynomial.C a p MvPolynomial.X i

structure Geo (I R : Type*) (n : ℕ) where
  length : ℕ
  body : Program (ArithGate I R) length
  old : Fin n → Fin length
  r : Fin length
  one : Fin length
  power : Fin length
  sum : Fin length

def Geo.base [Zero R] [One R] {n : ℕ}
    (p : Program (ArithGate I R) n) (r : Fin n) : Geo I R n where
  length := n+2
  body := .push (.push p (.constant 1)) (.constant 0)
  old := fun i => i.succ.succ
  r := r.succ.succ
  one := 1
  power := 1
  sum := 0

def Geo.double {n : ℕ} (g : Geo I R n) : Geo I R n where
  length := g.length+3
  body := .push (.push (.push g.body (.mul g.power g.power))
    (.add g.one.succ g.power.succ)) (.mul 0 g.sum.succ.succ)
  old := fun i => (g.old i).succ.succ.succ
  r := g.r.succ.succ.succ
  one := g.one.succ.succ.succ
  power := 2
  sum := 0

def Geo.advance {n : ℕ} (g : Geo I R n) : Geo I R n where
  length := g.length+2
  body := .push (.push g.body (.mul g.power g.r)) (.add g.sum.succ g.power.succ)
  old := fun i => (g.old i).succ.succ
  r := g.r.succ.succ
  one := g.one.succ.succ
  power := 1
  sum := 0

def geometric [Zero R] [One R] {n : ℕ}
    (p : Program (ArithGate I R) n) (r : Fin n) (k : ℕ) : Geo I R n :=
  Nat.binaryRec' (Geo.base p r) (fun b _ _ g => if b then g.double.advance else g.double) k

theorem geometric_cost [Zero R] [One R] {n : ℕ}
    (p : Program (ArithGate I R) n) (r : Fin n) (k : ℕ) :
    (geometric p r k).length ≤ n+2+5*k.size := by
  induction k using Nat.binaryRec' with
  | zero => simp [geometric,Geo.base]
  | bit b k h ih =>
    have hz : Nat.bit b k ≠ 0 := by simpa [Nat.bit_eq_zero_iff] using h
    rw [geometric,Nat.binaryRec'_eq b k h,Nat.size_bit hz]
    change (if b then (geometric p r k).double.advance else (geometric p r k).double).length ≤ _
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true,Geo.double,Geo.advance] <;> omega

private theorem geometric_double [CommRing S] (r : S) (k : ℕ) :
    (1+r^k)*(∑ j ∈ Finset.range k, r^j) = ∑ j ∈ Finset.range (2*k), r^j := by
  rw [two_mul,Finset.sum_range_add]
  simp_rw [pow_add]
  rw [← Finset.mul_sum]
  ring

def Geo.Correct [Ring R] [Ring S] (f : R →+* S) {n : ℕ}
    (p : Program (ArithGate I R) n) (r : Fin n) (k : ℕ) (g : Geo I R n) (x : I → S) : Prop :=
  (∀ i, (g.body.mapConstants f).values x (g.old i) = (p.mapConstants f).values x i) ∧
  (g.body.mapConstants f).values x g.r = (p.mapConstants f).values x r ∧
  (g.body.mapConstants f).values x g.one = 1 ∧
  (g.body.mapConstants f).values x g.power = ((p.mapConstants f).values x r)^k ∧
  (g.body.mapConstants f).values x g.sum =
    ∑ j ∈ Finset.range k, ((p.mapConstants f).values x r)^j

theorem geometric_correct [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (p : Program (ArithGate I R) n) (r : Fin n) (k : ℕ) (x : I → S) :
    (geometric p r k).Correct f p r k x := by
  induction k using Nat.binaryRec' with
  | zero =>
    rw [geometric,Nat.binaryRec'_zero]
    refine ⟨fun _ => rfl,rfl,?_,?_,?_⟩
    · change f 1 = 1; exact f.map_one
    · change f 1 = _^0; simp
    · change f 0 = ∑ _j ∈ Finset.range 0, _; simp
  | bit b k h ih =>
    rw [geometric,Nat.binaryRec'_eq b k h]
    change (if b then (geometric p r k).double.advance else (geometric p r k).double).Correct
      f p r (Nat.bit b k) x
    obtain ⟨ho,hr,h1,hp,hs⟩ := ih
    have hd : ((geometric p r k).double).Correct f p r (2*k) x := by
      refine ⟨ho,hr,h1,?_,?_⟩
      · change ((geometric p r k).body.mapConstants f).values x (geometric p r k).power *
          ((geometric p r k).body.mapConstants f).values x (geometric p r k).power = _
        rw [hp,← pow_add,two_mul]
      · change (((geometric p r k).body.mapConstants f).values x (geometric p r k).one +
          ((geometric p r k).body.mapConstants f).values x (geometric p r k).power) *
          ((geometric p r k).body.mapConstants f).values x (geometric p r k).sum = _
        rw [h1,hp,hs]
        exact geometric_double _ k
    cases b with
    | false => exact hd
    | true =>
      obtain ⟨ho,hr,h1,hp,hs⟩ := hd
      refine ⟨ho,hr,h1,?_,?_⟩
      · change ((geometric p r k).double.body.mapConstants f).values x (geometric p r k).double.power *
          ((geometric p r k).double.body.mapConstants f).values x (geometric p r k).double.r =
          ((p.mapConstants f).values x r)^(2*k+1)
        rw [hp,hr,pow_succ]
      · change ((geometric p r k).double.body.mapConstants f).values x (geometric p r k).double.sum +
          ((geometric p r k).double.body.mapConstants f).values x (geometric p r k).double.power =
          ∑ j ∈ Finset.range (2*k+1), ((p.mapConstants f).values x r)^j
        rw [hs,hp,Finset.sum_range_succ]

#print axioms shift_cost
#print axioms shift_values
#print axioms shift_formal
#print axioms geometric_cost
#print axioms geometric_correct

end Paper7.ArithmeticCompilation
