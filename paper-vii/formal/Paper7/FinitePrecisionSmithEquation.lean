import Paper7.FinitePrecisionSmithDiagonal
import Paper7.AlgebraTreeFormColumns

/-! The scalar equation and residual system actually produced by one pivot. -/
namespace Paper7.FinitePrecision.SmithDigits

open scoped BigOperators Matrix
open TreeDescent.Elimination TreeDescent.Elimination.Computation

abbrev Vec (p n : ℕ) := Fin n → Word p

def perm {p n : ℕ} (a : Fin (n+1)) (v : Vec p (n+1)) : Vec p (n+1) :=
  fun i => v (Equiv.swap 0 a i)

@[simp] theorem perm_perm {p n : ℕ} (a : Fin (n+1)) (v : Vec p (n+1)) :
    perm a (perm a v) = v := by funext i; simp [perm,Equiv.swap_apply_self]

def lastCoords {p n : ℕ} (x : Vec p (n+1)) : Vec p n := fun i => x i.succ

def transformedHead {p m n : ℕ} (g : Step p m n) (x : Vec p (n+1)) :=
  x 0+∑ j, g.row j*x j.succ

def residualRhs {p m n : ℕ} (g : Step p m n) (v : Vec p (m+1)) :=
  table fun i : Fin m => (primitive (g.col i*v 0)).bind fun a => primitive (v i.succ-a)

theorem residual_steps {p m n : ℕ} (g : Step p m n) (v : Vec p (m+1)) :
    (residualRhs g v).steps = 2*m := by
  simp [residualRhs,table,primitive,Computation.bind,Nat.mul_comm]

private theorem perm_action {p m n : ℕ} (B : Rect p (m+1) (n+1)) (g : Step p m n)
    (x : Vec p (n+1)) :
    placed B g.spot *ᵥ perm g.spot.2 x = perm g.spot.1 (B *ᵥ x) := by
  funext i
  exact Equiv.sum_comp (Equiv.swap 0 g.spot.2) (fun j => B (Equiv.swap 0 g.spot.1 i) j*x j)

private theorem head_action {p m n : ℕ} {B : Rect p (m+1) (n+1)} {g : Step p m n}
    (h : Correct B g) (x : Vec p (n+1)) :
    (placed B g.spot *ᵥ x) 0 = placed B g.spot 0 0 * transformedHead g x := by
  let M := placed B g.spot
  change (∑ j, M 0 j*x j) = M 0 0*(x 0+∑ j, g.row j*x j.succ)
  rw [Fin.sum_univ_succ,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [←mul_assoc,←h.row_eq]

private theorem tail_action {p m n : ℕ} {B : Rect p (m+1) (n+1)} {g : Step p m n}
    (h : Correct B g) (x : Vec p (n+1)) (i : Fin m) :
    (placed B g.spot *ᵥ x) i.succ =
      g.col i * (placed B g.spot *ᵥ x) 0 + (g.tail *ᵥ lastCoords x) i := by
  let M := placed B g.spot
  let a := M 0 0
  have he (j : Fin n) : M i.succ j.succ*x j.succ =
      (g.col i*a)*(g.row j*x j.succ)+g.tail i j*x j.succ := by
    rw [h.tail_eq,h.col_eq i]
    change M i.succ j.succ*x j.succ = (g.col i*a)*(g.row j*x j.succ) +
      (M i.succ j.succ-a*g.col i*g.row j)*x j.succ
    ring
  change (∑ j, M i.succ j*x j) = _
  rw [Fin.sum_univ_succ,head_action h]
  simp_rw [he]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  change M i.succ 0*x 0 + ((g.col i*a)*(∑ j, g.row j*x j.succ) + _) =
    g.col i*(a*(x 0 + ∑ j, g.row j*x j.succ)) + _
  have hc : M i.succ 0=a*g.col i := h.col_eq i
  rw [hc]
  unfold Matrix.mulVec dotProduct lastCoords
  ring

theorem step_equations {p m n : ℕ} {B : Rect p (m+1) (n+1)} {g : Step p m n}
    (h : Correct B g) (b : Vec p (m+1)) (x : Vec p (n+1)) :
    B *ᵥ x = b ↔
    placed B g.spot 0 0 * transformedHead g (perm g.spot.2 x) = perm g.spot.1 b 0 ∧
    g.tail *ᵥ lastCoords (perm g.spot.2 x) = (residualRhs g (perm g.spot.1 b)).value := by
  let M := placed B g.spot
  let u := perm g.spot.2 x
  let v := perm g.spot.1 b
  have perm_eq : B *ᵥ x=b ↔ M *ᵥ u=v := by
    rw [perm_action]
    constructor
    · exact fun e => congrArg (perm g.spot.1) e
    · intro e
      simpa only [v,perm_perm] using congrArg (perm g.spot.1) e
  rw [perm_eq]
  constructor
  · intro hx
    refine ⟨(head_action h u).symm.trans (congrFun hx 0),?_⟩
    funext i
    have e := tail_action h u i
    change M *ᵥ u=v at hx
    change (M *ᵥ u) i.succ=g.col i*(M *ᵥ u) 0+_ at e
    rw [hx] at e
    change _ = v i.succ-g.col i*v 0
    exact eq_sub_of_add_eq' e.symm
  · rintro ⟨head,tail⟩
    have hh : (M *ᵥ u) 0=v 0 := (head_action h u).trans head
    funext j
    cases j using Fin.cases with
    | zero => exact hh
    | succ i =>
      rw [tail_action h u i]
      change g.col i*(M *ᵥ u) 0+(g.tail *ᵥ lastCoords u) i=v i.succ
      rw [hh]
      have ht : (g.tail *ᵥ lastCoords u) i=v i.succ-g.col i*v 0 := congrFun tail i
      rw [ht]
      abel

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.step_equations
