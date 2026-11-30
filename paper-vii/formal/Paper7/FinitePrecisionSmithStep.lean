import Paper7.FinitePrecisionSmithPivot

/-! A recorded dyadic Smith step. The minimum-residue pivot is exchanged
with the corner and one odd-unit inverse is shared by its entire row and column. -/

namespace Paper7.FinitePrecision.SmithDigits

open scoped BigOperators
open TreeDescent.Elimination TreeDescent.Elimination.Computation

abbrev Rect (p m n : ℕ) := Matrix (Fin m) (Fin n) (Word p)

structure Step (p m n : ℕ) where
  spot : Fin (m+1) × Fin (n+1)
  exponent : ℕ
  unit : Word p
  inv : Word p
  col : Fin m → Word p
  row : Fin n → Word p
  tail : Rect p m n

def placed {p m n : ℕ} (B : Rect p (m+1) (n+1)) (spot : Fin (m+1) × Fin (n+1)) :
    Rect p (m+1) (n+1) := fun i j => B (Equiv.swap 0 spot.1 i) (Equiv.swap 0 spot.2 j)

def unitData {p : ℕ} (s : ℕ) (a : Word p) : Computation (Word p × Word p) :=
  (primitive (decide (a=0))).bind fun zero => if zero then pure (1,1) else
    (primitive (shift s a)).bind fun u =>
      (primitive (WordSimulation.newtonValue u (Nat.clog 2 p))).map fun inv => (u,inv)

theorem unitData_value {p : ℕ} (a : Word p) :
    (unitData (order a) a).value = (unitPart a,inversePart a) := by
  by_cases h : a=0 <;> simp [unitData,Computation.bind,Computation.map,Computation.pure,primitive,unitPart,inversePart,h]

theorem unitData_cost {p : ℕ} (s : ℕ) (a : Word p) : (unitData s a).steps ≤ 3 := by
  by_cases h : a=0 <;> simp [unitData,Computation.bind,Computation.map,Computation.pure,primitive,h]

def factorEntry {p : ℕ} (s : ℕ) (u x : Word p) :=
  (primitive (shift s x)).bind fun y => primitive (y*u)

def rows {p m n : ℕ} (M : Rect p (m+1) (n+1)) (s : ℕ) (u : Word p) :=
  table fun j : Fin n => factorEntry s u (M 0 j.succ)

def cols {p m n : ℕ} (M : Rect p (m+1) (n+1)) (s : ℕ) (u : Word p) :=
  table fun i : Fin m => factorEntry s u (M i.succ 0)

def residual {p m n : ℕ} (M : Rect p (m+1) (n+1)) (r : Fin n → Word p) :=
  table fun i : Fin m => table fun j : Fin n =>
    (primitive (M i.succ 0*r j)).bind fun t => primitive (M i.succ j.succ-t)

def step {p m n : ℕ} (B : Rect p (m+1) (n+1)) : Computation (Step p m n) :=
  (select B).bind fun z =>
    let M := placed B z
    let a := M 0 0
    (primitive (order a)).bind fun s => (unitData s a).bind fun u =>
    (rows M s u.2).bind fun r => (cols M s u.2).bind fun c =>
    (residual M r).map fun S => ⟨z,s,u.1,u.2,c,r,S⟩

theorem step_cost {p m n : ℕ} (B : Rect p (m+1) (n+1)) :
    (step B).steps ≤ 5*(m+1)*(n+1) + 3*(m+1) + 3*(n+1) + 4 := by
  let M := placed B (select B).value
  let a := M 0 0
  have h := unitData_cost (order a) a
  simp only [step,Computation.bind,Computation.map,primitive,select_steps]
  simp only [rows,cols,residual,table,factorEntry,Computation.bind,primitive,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ + (1 + ((unitData (order a) a).steps + _)) ≤ _
  nlinarith

structure Correct {p m n : ℕ} (B : Rect p (m+1) (n+1)) (g : Step p m n) : Prop where
  exp : g.exponent = order (placed B g.spot 0 0)
  unit_eq : g.unit = unitPart (placed B g.spot 0 0)
  inv_eq : g.inv = inversePart (placed B g.spot 0 0)
  minimum : ∀ i j, g.exponent ≤ order (placed B g.spot i j)
  col_eq : ∀ i, placed B g.spot i.succ 0 = placed B g.spot 0 0 * g.col i
  row_eq : ∀ j, placed B g.spot 0 j.succ = placed B g.spot 0 0 * g.row j
  tail_eq : ∀ i j, g.tail i j = placed B g.spot i.succ j.succ - placed B g.spot i.succ 0 * g.row j

theorem step_correct {p m n : ℕ} (B : Rect p (m+1) (n+1)) : Correct B (step B).value := by
  let z := (select B).value
  let M := placed B z
  let a := M 0 0
  have hmin (i j) : order a ≤ order (M i j) := by
    simpa [a,M,placed,z] using select_le B (Equiv.swap 0 z.1 i) (Equiv.swap 0 z.2 j)
  have e := unitData_value a
  have ei := congrArg Prod.snd e
  refine ⟨rfl,congrArg Prod.fst e,ei,hmin,?_,?_,fun _ _ => rfl⟩
  · intro i
    change M i.succ 0 = a * (shift (order a) (M i.succ 0) * (unitData (order a) a).value.2)
    rw [ei]
    exact (mul_quotient a _ (hmin _ _)).symm
  · intro j
    change M 0 j.succ = a * (shift (order a) (M 0 j.succ) * (unitData (order a) a).value.2)
    rw [ei]
    exact (mul_quotient a _ (hmin _ _)).symm

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.step_correct
#print axioms Paper7.FinitePrecision.SmithDigits.step_cost
