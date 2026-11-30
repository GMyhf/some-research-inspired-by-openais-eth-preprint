import Paper7.QuadraticVerifier
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The character expansion for a whole system of explicit binary quadratic
constraints, with the previous coefficient-table solver as the inner algorithm. -/

namespace Paper7.QuadraticVerifier

open scoped BigOperators

variable {T : Type} [Fintype T]

@[simp] theorem dot_sum (l : T → X n) (x : X n) :
    dot (fun i => ∑ t, l t i) x = ∑ t, dot (l t) x := by
  simp only [dot, Finset.sum_mul]
  exact Finset.sum_comm

@[simp] theorem bil_sum (q : T → Fin n → Fin n → F) (x : X n) :
    bil (fun i j => ∑ t, q t i j) x = ∑ t, bil (q t) x := by simp [bil]

@[simp] theorem bil_scale (c : F) (q : Fin n → Fin n → F) (x : X n) :
    bil (fun i j => c*q i j) x = c*bil q x := by simp [bil]

def weighted (qs : Fin r → Poly n) (weights : X r) : Poly n :=
  poly (∑ t, weights t*(qs t).c) (fun i => ∑ t, weights t*(qs t).l i)
    (fun i j => ∑ t, weights t*(qs t).q i j)

theorem weighted_eval (qs : Fin r → Poly n) (weights : X r) (x : X n) :
    (weighted qs weights).eval x = dot (fun t => (qs t).eval x) weights := by
  simp only [weighted, Poly.eval, poly_c, poly_l, poly_q, dot_sum, bil_sum, dot_scale, bil_scale]
  unfold dot
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem orthogonal : (r : ℕ) → (y : X r) →
    ∑ w : X r, phase (dot y w) = if ∀ i, y i=0 then (2:ℤ)^r else 0
  | 0, y => by simp [dot, phase]
  | r+1, y => by
    rw [sum_split _ 0]
    simp only [dot_insert]
    simp_rw [mul_comm (y 0), phase_one]
    by_cases h : y 0=0
    · by_cases htail : ∀ i : Fin r, y i.succ=0
      · have hall : ∀ i, y i=0 := Fin.forall_fin_succ.mpr ⟨h,htail⟩
        simp [h,hall, ← Finset.mul_sum, orthogonal r, Function.comp_def, pow_succ, mul_comm]
      · have hbad : ¬ ∀ i, y i=0 := fun hall => htail (fun i => hall i.succ)
        simp [h,hbad, ← Finset.mul_sum, orthogonal r, Function.comp_def, htail]
    · simp [h, Fin.forall_fin_succ]

def zeros (qs : Fin r → Poly n) := Finset.univ.filter fun x : X n => ∀ j, (qs j).eval x=0

/-- This algorithm enumerates 2^r character masks, using one polynomial-size
quadratic elimination for each mask. It never enumerates 2^n witness inputs. -/
def characterSum (qs : Fin r → Poly n) : ℤ := ∑ t : X r, (solve n (weighted qs t)).value

def count (qs : Fin r → Poly n) : ℤ := characterSum qs / 2^r

theorem characterSum_exact (qs : Fin r → Poly n) : characterSum qs = (2:ℤ)^r*(zeros qs).card := by
  unfold characterSum
  simp only [solve_correct, gap, weighted_eval]
  rw [Finset.sum_comm]
  simp only [orthogonal]
  rw [zeros, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

theorem count_correct (qs : Fin r → Poly n) : count qs=(zeros qs).card := by
  rw [count, characterSum_exact, Int.mul_ediv_cancel_left _ (by positivity)]

theorem card_cube (n : ℕ) : Fintype.card (X n)=2^n := by simp [X, F]

theorem gap_abs_le (q : Poly n) : |gap q| ≤ (2:ℤ)^n := by
  calc
    _ ≤ ∑ x : X n, |phase (q.eval x)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [phase, abs_ite]

/-- The counters of all inner solves with their genuine table construction
charges. Making a single weighted system additionally takes r+1 accesses per
entry of its dense coefficient table. -/
theorem system_cells (qs : Fin r → Poly n) :
    ∑ t : X r, (solve n (weighted qs t)).cells ≤ 2^r*(12*(n+1)^3) := by
  calc
    _ ≤ ∑ _t : X r, (12*(n+1)^3) := Finset.sum_le_sum fun t _ => (solve_work n (weighted qs t)).2
    _ = _ := by simp

end Paper7.QuadraticVerifier

#print axioms Paper7.QuadraticVerifier.weighted_eval
#print axioms Paper7.QuadraticVerifier.orthogonal
#print axioms Paper7.QuadraticVerifier.characterSum_exact
#print axioms Paper7.QuadraticVerifier.count_correct
#print axioms Paper7.QuadraticVerifier.gap_abs_le
#print axioms Paper7.QuadraticVerifier.system_cells
