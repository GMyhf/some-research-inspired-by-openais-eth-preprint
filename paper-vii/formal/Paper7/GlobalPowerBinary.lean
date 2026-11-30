import Paper7.GlobalPowerProgram
import Mathlib.Data.Nat.Size

/-! Actual binary-power input gadgets for the signed and finite-field
variants. Original inputs remain free leaves. Each exponent bit squares
all current powers and, for a one bit, multiplies by the original input.
The unchanged original DAG is then appended exactly once. -/
namespace Paper7.GlobalPower
open SharedCircuit BalancedFactors
variable {m n : ℕ} {R S : Type} [CommRing S]

def Prelude.one [One R] : Prelude m R := ⟨0,.empty,fun _ => .leaf (.inr 1)⟩

def Prelude.timesInput (p : Prelude m R) (i : Fin m) : Prelude m R where
  size := p.size+1
  body := p.body.push ⟨.mul,p.inputs i,.leaf (.inl i)⟩
  inputs j := if j=i then .gate 0 else liftRef (p.inputs j)

theorem Prelude.timesInput_value (p : Prelude m R) (i j : Fin m) (x : Fin m → S) (f : R → S) :
    (p.timesInput i).values x f j = if j=i then p.values x f j*x j else p.values x f j := by
  by_cases h : j=i
  · subst j
    simp [timesInput, values, Program.run, Node.value, Binary.value, Ref.value]
  · simp only [values, timesInput, if_neg h, Program.run]
    exact lift_value ..

def Prelude.multiplySteps (is : List (Fin m)) (p : Prelude m R) : Prelude m R :=
  match is with
  | [] => p
  | i::is => multiplySteps is (p.timesInput i)

theorem Prelude.multiplySteps_size (is : List (Fin m)) (p : Prelude m R) :
    (p.multiplySteps is).size = p.size+is.length := by
  induction is generalizing p with
  | nil => simp [multiplySteps]
  | cons i is ih => simp [multiplySteps, ih, timesInput, Nat.add_comm, Nat.add_left_comm]

theorem Prelude.multiplySteps_value (is : List (Fin m)) (p : Prelude m R)
    (x : Fin m → S) (f : R → S) (j : Fin m) :
    (p.multiplySteps is).values x f j = p.values x f j*(x j)^(is.count j) := by
  induction is generalizing p with
  | nil => simp [multiplySteps]
  | cons i is ih =>
    rw [multiplySteps, ih, timesInput_value]
    by_cases h : j=i
    · subst j
      simp only [if_true,List.count_cons_self,pow_succ]
      ring
    · simp [h, Ne.symm h]

def Prelude.binaryStep (p : Prelude m R) (b : Bool) : Prelude m R :=
  let squared := p.steps (List.finRange m)
  if b then squared.multiplySteps (List.finRange m) else squared

theorem Prelude.binaryStep_size (p : Prelude m R) (b : Bool) :
    (p.binaryStep b).size ≤ p.size+2*m := by
  cases b <;> simp [binaryStep,multiplySteps_size,steps_size] <;> omega

theorem Prelude.binaryStep_value (p : Prelude m R) (b : Bool) (x : Fin m → S)
    (f : R → S) (j : Fin m) :
    (p.binaryStep b).values x f j = (p.values x f j)^2*(x j)^(if b then 1 else 0) := by
  cases b <;> simp [binaryStep,multiplySteps_value,steps_value]

def binaryPrelude (m e : ℕ) (R : Type) [CommRing R] : Prelude m R :=
  Nat.binaryRec' Prelude.one (fun b _ _ p => p.binaryStep b) e

variable [CommRing R]

theorem binaryPrelude_size (e : ℕ) :
    (binaryPrelude m e R).size ≤ m*(2*e.size) := by
  induction e using Nat.binaryRec' with
  | zero => simp [binaryPrelude, Prelude.one]
  | bit b e valid ih =>
    have hz : Nat.bit b e≠0 := by simpa [Nat.bit_eq_zero_iff] using valid
    rw [binaryPrelude, Nat.binaryRec'_eq b e valid, Nat.size_bit hz]
    have h := Prelude.binaryStep_size (binaryPrelude m e R) b
    change ((binaryPrelude m e R).binaryStep b).size ≤ _
    change (binaryPrelude m e R).size ≤ _ at ih
    calc
      _ ≤ (binaryPrelude m e R).size+2*m := h
      _ ≤ m*(2*e.size)+2*m := Nat.add_le_add_right ih _
      _ = _ := by simp only [Nat.succ_eq_add_one]; ring

theorem binaryPrelude_value (e : ℕ) (x : Fin m → S) (f : R →+* S) (j : Fin m) :
    (binaryPrelude m e R).values x f j = (x j)^e := by
  induction e using Nat.binaryRec' with
  | zero =>
    simp only [binaryPrelude, Nat.binaryRec'_zero]
    change f 1 = (x j)^0
    simp
  | bit b e valid ih =>
    rw [binaryPrelude, Nat.binaryRec'_eq b e valid, Prelude.binaryStep_value]
    change ((binaryPrelude m e R).values x f j)^2*_ = _
    rw [ih,← pow_mul,← pow_add]
    cases b <;> congr 1 <;> simp [Nat.bit, mul_two, two_mul]

def generalTransform (e : ℕ) (p : Program (Node (Leaves m R)) n) : Pack m R n :=
  append (binaryPrelude m e R) p

theorem general_size (e : ℕ) (p : Program (Node (Leaves m R)) n) :
    (generalTransform e p).state.size ≤ n+m*(2*e.size) := by
  rw [generalTransform,append_size]
  have h := binaryPrelude_size (m:=m) (R:=R) e
  omega

theorem general_values (e : ℕ) (p : Program (Node (Leaves m R)) n)
    (x : Fin m → S) (f : R →+* S) (i : Fin n) :
    (generalTransform e p).state.body.run (Node.value (Sum.elim x f))
      ((generalTransform e p).keep i) =
      p.run (Node.value (Sum.elim (fun j => (x j)^e) f)) i := by
  have h := (append_values (binaryPrelude m e R) p x f).2 i
  have hx : (binaryPrelude m e R).values x f = fun j => (x j)^e := funext (binaryPrelude_value e x f)
  simpa only [hx] using h

#print axioms binaryPrelude_size
#print axioms binaryPrelude_value
#print axioms general_values
end Paper7.GlobalPower
