import Paper7.AlgebraBalancedProgram
import Mathlib.Data.List.FinRange

/-! The GB2 input prelude is an actual shared arithmetic DAG. Each listed
input occurrence appends one square, retains every prior register, and
updates the public input wire. Repeating the complete input list b times
costs exactly m*b multiplication gates.
-/
namespace Paper7.GlobalPower
open SharedCircuit BalancedFactors

variable {m : ℕ} {R S : Type} [CommRing S]
abbrev Leaves (m : ℕ) (R : Type) := Fin m ⊕ R

def liftRef {A : Type} {n : ℕ} : Ref A n → Ref A (n+1)
  | .leaf a => .leaf a
  | .gate i => .gate i.succ

omit [CommRing S] in
theorem lift_value {A : Type} {n : ℕ} (leaf : A → S) (old : Fin n → S) (new : S) (r : Ref A n) :
    (liftRef r).value leaf (Fin.cases new old) = r.value leaf old := by
  cases r <;> rfl

structure Prelude (m : ℕ) (R : Type) where
  size : ℕ
  body : Program (Node (Leaves m R)) size
  inputs : Fin m → Ref (Leaves m R) size

def Prelude.initial : Prelude m R := ⟨0,.empty,fun i => .leaf (.inl i)⟩

def Prelude.square (p : Prelude m R) (i : Fin m) : Prelude m R where
  size := p.size+1
  body := p.body.push ⟨.mul,p.inputs i,p.inputs i⟩
  inputs j := if j=i then .gate 0 else liftRef (p.inputs j)

def Prelude.values (p : Prelude m R) (x : Fin m → S) (f : R → S) (i : Fin m) : S :=
  (p.inputs i).value (Sum.elim x f) (p.body.run (Node.value (Sum.elim x f)))

theorem Prelude.square_value (p : Prelude m R) (i j : Fin m) (x : Fin m → S) (f : R → S) :
    (p.square i).values x f j = if j=i then (p.values x f j)^2 else p.values x f j := by
  by_cases h : j=i
  · subst j
    simp [square, values, Program.run, Node.value, Binary.value, Ref.value, pow_two]
  · simp only [values, square, if_neg h, Program.run]
    exact lift_value ..

def Prelude.steps (is : List (Fin m)) (p : Prelude m R) : Prelude m R :=
  match is with
  | [] => p
  | i::is => steps is (p.square i)

theorem Prelude.steps_size (is : List (Fin m)) (p : Prelude m R) :
    (p.steps is).size = p.size+is.length := by
  induction is generalizing p with
  | nil => simp [steps]
  | cons i is ih => simp [steps, ih, square, Nat.add_comm, Nat.add_left_comm]

theorem Prelude.steps_value (is : List (Fin m)) (p : Prelude m R) (x : Fin m → S) (f : R → S) (j : Fin m) :
    (p.steps is).values x f j = (p.values x f j)^(2^(is.count j)) := by
  induction is generalizing p with
  | nil => simp [steps]
  | cons i is ih =>
    rw [steps, ih, square_value]
    by_cases h : j=i
    · subst j
      simp only [if_true, List.count_cons_self]
      rw [Nat.pow_succ, ← pow_mul, Nat.mul_comm 2]
    · simp [h, Ne.symm h]

def schedule (m b : ℕ) : List (Fin m) := (List.replicate b (List.finRange m)).flatten

theorem schedule_length (m b : ℕ) : (schedule m b).length = m*b := by
  simp [schedule, List.length_flatten, Nat.mul_comm]

theorem schedule_count (m b : ℕ) (i : Fin m) : (schedule m b).count i = b := by
  simp [schedule, List.count_flatten]

def prelude (m b : ℕ) (R : Type) : Prelude m R :=
  Prelude.steps (schedule m b) Prelude.initial

theorem prelude_size (m b : ℕ) (R : Type) : (prelude m b R).size = m*b := by
  rw [prelude, Prelude.steps_size, schedule_length]
  simp [Prelude.initial]

theorem prelude_value (m b : ℕ) (x : Fin m → S) (f : R → S) (i : Fin m) :
    (prelude m b R).values x f i = (x i)^(2^b) := by
  rw [prelude, Prelude.steps_value, schedule_count]
  rfl

#print axioms prelude_size
#print axioms prelude_value
end Paper7.GlobalPower
