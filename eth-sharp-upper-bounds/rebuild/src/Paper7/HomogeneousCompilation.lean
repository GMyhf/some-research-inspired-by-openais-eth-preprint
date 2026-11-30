import Paper7.DivisionElimination
import Paper7.AlgebraTreeCircuit
import Mathlib.Algebra.Polynomial.Coeff

/-! A convolution compiler for the actual indexed arithmetic DAG.
It retains all coefficients through d at each register and reuses them.
The output is a circuit, not a coefficient-extraction instruction. -/

namespace Paper7.HomogeneousCompilation

open SharedCircuit TreeDescent
open scoped BigOperators

variable {R S : Type*} {I O : Type} [CommRing R] [CommRing S]

def _root_.Paper7.TreeDescent.Wire.evalMap (f : R →+* S) (x : I → S) (w : Wire R I) : S := w.elim x f

def _root_.Paper7.TreeDescent.Circuit.evalMap (f : R →+* S) : {I O : Type} → Circuit R I O → (I → S) → O → S
  | _, _, .wiring w, x => fun i => Wire.evalMap f x (w i)
  | _, _, .gate op a b, x => fun _ => op.eval (Wire.evalMap f x a) (Wire.evalMap f x b)
  | _, _, .seq p q, x => q.evalMap f (p.evalMap f x)
  | _, _, .par p q, x => Sum.elim (p.evalMap f x) (q.evalMap f x)
  | _, _, .bundle ps, x => fun i => (ps i).evalMap f x ()

def _root_.Paper7.TreeDescent.Expr.evalMap (f : R →+* S) (x : I → S) : Expr R I → S
  | .atom w => Wire.evalMap f x w
  | .binary op a b => op.eval (a.evalMap f x) (b.evalMap f x)

theorem expr_compile (f : R →+* S) (e : Expr R I) (x : I → S) :
    e.compile.evalMap f x () = e.evalMap f x := by
  induction e <;> simp_all [Expr.compile,Circuit.evalMap,Expr.evalMap,Wire.evalMap]

theorem sumExpr_evalMap (f : R →+* S) (n : ℕ) (e : Fin n → Expr R I) (x : I → S) :
    (sumExpr n e).evalMap f x = ∑ i, (e i).evalMap f x := by
  induction n with
  | zero => simp [sumExpr,Expr.evalMap,Wire.evalMap]
  | succ n ih => simp [sumExpr,Expr.evalMap,Op.eval,Fin.sum_univ_succ,ih]

abbrev State (I : Type) (n d : ℕ) := I ⊕ (Fin n × Fin (d+1))

def coefficientWire {n d : ℕ} (i : Fin n) (k : Fin (d+1)) : Expr R (State I n d) :=
  .atom (.inl (.inr (i,k)))

def convolutionLeft {d : ℕ} (k : Fin (d+1)) (j : Fin (k.val+1)) : Fin (d+1) :=
  ⟨j.val,by omega⟩

def convolutionRight {d : ℕ} (k : Fin (d+1)) (j : Fin (k.val+1)) : Fin (d+1) :=
  ⟨k.val-j.val,by omega⟩

def gateCoefficient {n d : ℕ} (g : ArithGate I R n) (k : Fin (d+1)) : Expr R (State I n d) :=
  match g with
  | .input i => if k.val=1 then .atom (.inl (.inl i)) else .atom (.inr 0)
  | .constant c => .atom (.inr (if k.val=0 then c else 0))
  | .add i j => .binary .add (coefficientWire i k) (coefficientWire j k)
  | .sub i j => .binary .add (coefficientWire i k)
      (.binary .mul (.atom (.inr (-1))) (coefficientWire j k))
  | .mul i j => sumExpr (k.val+1) (fun t =>
      .binary .mul (coefficientWire i (convolutionLeft k t))
        (coefficientWire j (convolutionRight k t)))
  | .oneMinus i => .binary .add (.atom (.inr (if k.val=0 then 1 else 0)))
      (.binary .mul (.atom (.inr (-1))) (coefficientWire i k))

theorem gateCoefficient_cost {n d : ℕ} (g : ArithGate I R n) (k : Fin (d+1)) :
    (gateCoefficient g k).ops ≤ 2*(d+1) := by
  cases g <;>
    simp [gateCoefficient,coefficientWire,sumExpr_ops,Expr.ops] <;> (try split_ifs) <;>
    (try simp [Expr.ops]) <;> omega

def valuedState {n d : ℕ} (x : I → S) (a : Fin n → Polynomial S) : State I n d → S :=
  Sum.elim x (fun z => (a z.1).coeff z.2.val)

theorem gateCoefficient_correct (f : R →+* S) {n d : ℕ}
    (g : ArithGate I R n) (k : Fin (d+1)) (x : I → S) (a : Fin n → Polynomial S) :
    (gateCoefficient g k).evalMap f (valuedState x a) =
      (ArithGate.interpret (fun i => Polynomial.C (x i)*Polynomial.X)
        (g.mapConstants (Polynomial.C.comp f)) a).coeff k.val := by
  cases g with
  | input i =>
    by_cases hk : k.val=1 <;>
      simp [gateCoefficient,hk,Expr.evalMap,Wire.evalMap,valuedState,ArithGate.mapConstants,
        ArithGate.interpret,Polynomial.coeff_X,eq_comm]
  | constant c =>
    change f (if k.val=0 then c else 0) = (Polynomial.C (f c)).coeff k.val
    rw [Polynomial.coeff_C]
    split_ifs <;> simp_all
  | add i j =>
    simp [gateCoefficient,Expr.evalMap,Wire.evalMap,coefficientWire,valuedState,
      ArithGate.mapConstants,ArithGate.interpret,Op.eval]
  | sub i j =>
    simp [gateCoefficient,Expr.evalMap,Wire.evalMap,coefficientWire,valuedState,
      ArithGate.mapConstants,ArithGate.interpret,Op.eval,sub_eq_add_neg]
  | mul i j =>
    simp only [gateCoefficient,sumExpr_evalMap,Expr.evalMap,coefficientWire,Wire.evalMap,
      valuedState,Sum.elim_inl,Sum.elim_inr,Op.eval,convolutionLeft,convolutionRight,
      ArithGate.mapConstants,ArithGate.interpret]
    rw [Polynomial.coeff_mul]
    rw [show (∑ z ∈ Finset.antidiagonal k.val, (a i).coeff z.1*(a j).coeff z.2) =
      ∑ j0 ∈ Finset.range (k.val+1), (a i).coeff j0*(a j).coeff (k.val-j0) from
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l r => (a i).coeff l*(a j).coeff r) k.val]
    exact Fin.sum_univ_eq_sum_range (fun z : ℕ => (a i).coeff z*(a j).coeff (k.val-z)) (k.val+1)
  | oneMinus i =>
    simp [gateCoefficient,Expr.evalMap,Wire.evalMap,coefficientWire,valuedState,
      ArithGate.mapConstants,ArithGate.interpret,Op.eval,sub_eq_add_neg,apply_ite,
      Polynomial.coeff_one]

def appendCoefficients {n d : ℕ} (g : ArithGate I R n) :
    Circuit R (State I n d) (State I (n+1) d) :=
  .seq (.par (.wiring (fun i => .inl i)) (.bundle (fun k => (gateCoefficient g k).compile)))
    (.wiring (fun z => match z with
      | .inl i => .inl (.inl (.inl i))
      | .inr (i,k) => Fin.cases (.inl (.inr k))
          (fun j => .inl (.inl (.inr (j,k)))) i))

theorem appendCoefficients_cost {n d : ℕ} (g : ArithGate I R n) :
    (appendCoefficients (d := d) g).gates ≤ 2*(d+1)^2 := by
  simp only [appendCoefficients,Circuit.gates,Expr.compile_ops,zero_add,add_zero]
  calc
    _ ≤ ∑ _k : Fin (d+1), 2*(d+1) := Finset.sum_le_sum fun k _ => gateCoefficient_cost g k
    _ = _ := by simp; ring

theorem appendCoefficients_correct (f : R →+* S) {n d : ℕ}
    (g : ArithGate I R n) (x : I → S) (a : Fin n → Polynomial S) :
    (appendCoefficients (d := d) g).evalMap f (valuedState x a) =
      valuedState x (Fin.cases
        (ArithGate.interpret (fun i => Polynomial.C (x i)*Polynomial.X)
          (g.mapConstants (Polynomial.C.comp f)) a) a) := by
  funext z
  rcases z with i | ⟨i,k⟩
  · rfl
  · refine Fin.cases ?_ (fun _ => rfl) i
    exact (expr_compile f _ _).trans (gateCoefficient_correct f g k x a)

def compileCoefficients (d : ℕ) : {n : ℕ} → Program (ArithGate I R) n → Circuit R I (State I n d)
  | _, .empty => .wiring (fun z => match z with
      | .inl i => .inl i
      | .inr (i,_) => i.elim0)
  | _, .push p g => .seq (compileCoefficients d p) (appendCoefficients g)

theorem compileCoefficients_cost (d : ℕ) {n : ℕ} (p : Program (ArithGate I R) n) :
    (compileCoefficients d p).gates ≤ 2*n*(d+1)^2 := by
  induction p with
  | empty => simp [compileCoefficients,Circuit.gates]
  | @push n p g ih =>
    change (compileCoefficients d p).gates+(appendCoefficients (d := d) g).gates ≤ _
    have hh := appendCoefficients_cost (d := d) g
    nlinarith

theorem compileCoefficients_correct (f : R →+* S) (d : ℕ) {n : ℕ}
    (p : Program (ArithGate I R) n) (x : I → S) :
    (compileCoefficients d p).evalMap f x =
      valuedState x ((p.mapConstants (Polynomial.C.comp f)).values
        (fun i => Polynomial.C (x i)*Polynomial.X)) := by
  induction p with
  | empty =>
    funext z
    rcases z with i | ⟨i,_⟩
    · rfl
    · exact i.elim0
  | push p g ih =>
    change (appendCoefficients g).evalMap f ((compileCoefficients d p).evalMap f x) = _
    rw [ih]
    exact appendCoefficients_correct f g x _

def extract (d : ℕ) {n : ℕ} (p : Program (ArithGate I R) n) (i : Fin n) : Circuit R I Unit :=
  .seq (compileCoefficients d p) (.wiring fun _ => .inl (.inr (i,⟨d,by omega⟩)))

theorem extract_cost (d : ℕ) {n : ℕ} (p : Program (ArithGate I R) n) (i : Fin n) :
    (extract d p i).gates ≤ 2*n*(d+1)^2 := by
  exact (Nat.add_zero _).le.trans (compileCoefficients_cost d p)

theorem extract_polynomial (d : ℕ) {n : ℕ} (p : Program (ArithGate I R) n) (i : Fin n) :
    (extract d p i).evalMap MvPolynomial.C MvPolynomial.X () =
      MvPolynomial.homogeneousComponent d (p.formal.values MvPolynomial.X i) := by
  have he := compileCoefficients_correct (MvPolynomial.C : R →+* MvPolynomial I R) d p MvPolynomial.X
  change (compileCoefficients d p).evalMap MvPolynomial.C MvPolynomial.X (.inr (i,⟨d,by omega⟩)) = _
  rw [he]
  change (((p.mapConstants (Polynomial.C.comp MvPolynomial.C)).values
    (fun j => Polynomial.C (MvPolynomial.X j)*Polynomial.X)) i).coeff d = _
  rw [← ArithmeticCompilation.formal_eval₂]
  exact DegreeComponent.scale_coefficient _ d

#print axioms gateCoefficient_correct
#print axioms compileCoefficients_cost
#print axioms compileCoefficients_correct
#print axioms extract_cost
#print axioms extract_polynomial

end Paper7.HomogeneousCompilation
