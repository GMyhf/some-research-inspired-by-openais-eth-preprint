import Paper7.FinitePrecisionNativeKernel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A matrix of two separated summands can have an everywhere-legal
global unit inverse of arbitrarily large ordinary rational rank. -/

namespace Paper7.PermissionCauchy

open Finset Polynomial
open scoped Polynomial BigOperators Matrix Classical

variable {F : Type} [Field F] {n : ℕ}

def kernel (x y : Fin n → F) : Matrix (Fin n) (Fin n) F := fun i j => (x i - y j)⁻¹
noncomputable def panel (y v : Fin n → F) : F[X] :=
  ∑ j, C (v j) * ∏ h ∈ univ.erase j, (X - C (y h))

theorem rank (x y : Fin n → F) (rows : Function.Injective x) (cols : Function.Injective y)
    (distinct : ∀ i j, x i ≠ y j) : (kernel x y).rank = n := by
  have zero (v : Fin n → F) (hz : (kernel x y).mulVec v = 0) : v = 0 := by
    by_cases empty : n = 0
    · subst n; funext i; exact i.elim0
    have degree : (panel y v).natDegree ≤ n-1 := by
      apply natDegree_sum_le_of_forall_le
      intro j _
      apply (natDegree_C_mul_le ..).trans
      apply (natDegree_prod_le ..).trans
      simp [card_erase_of_mem]
    have roots (i : Fin n) : (panel y v).eval (x i) = 0 := by
      let f (j : Fin n) := x i - y j
      have mult (j : Fin n) : (v j) * (∏ h ∈ univ.erase j, f h) =
          (∏ h, f h) * ((kernel x y) i j * v j) := by
        rw [← mul_prod_erase univ (f := f) (mem_univ j)]
        change _ = f j * _ * ((f j)⁻¹ * v j)
        have nz : f j ≠ 0 := sub_ne_zero.mpr (distinct i j)
        field_simp
      rw [panel, eval_finset_sum]
      simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      change (∑ j, v j * ∏ h ∈ univ.erase j, f h) = _
      simp_rw [mult]
      rw [← mul_sum]
      have h : (∑ j, (kernel x y) i j * v j) = 0 := congrFun hz i
      rw [h, mul_zero]
    have dead := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (panel y v) rows roots
      (by rw [Fintype.card_fin]; omega)
    funext j
    have rend (h : Fin n) (ne : h ≠ j) :
        (∏ m ∈ univ.erase h, (y j - y m)) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨ne.symm, mem_univ _⟩) (sub_self _)
    have val := congrArg (fun f : F[X] => f.eval (y j)) dead
    simp only [panel, eval_finset_sum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_zero] at val
    rw [sum_eq_single j (fun h _ ne => by rw [rend h ne, mul_zero]) (by simp)] at val
    have p : (∏ m ∈ univ.erase j, (y j - y m)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun m hm => sub_ne_zero.mpr (fun e => (mem_erase.mp hm).1 (cols e).symm))
    exact (mul_eq_zero.mp val).resolve_right p
  have inj : Function.Injective (kernel x y).mulVec := by
    intro v w h
    apply sub_eq_zero.mp
    exact zero (v-w) (by rw [Matrix.mulVec_sub, h, sub_self])
  simpa only [Fintype.card_fin] using (kernel x y).rank_of_isUnit (Matrix.mulVec_injective_iff_isUnit.mp inj)

def evenRow (i : Fin n) : ℤ := 2 * (i.val : ℤ)
def oddColumn (j : Fin n) : ℤ := 2 * (j.val : ℤ) + 1

theorem example_all (n : ℕ) :
    (∀ i j : Fin n, IsUnit ((evenRow i + oddColumn j : ℤ) : TruncatedProbeMenu.Base)) ∧
      (Matrix.of (fun i j : Fin n => ((evenRow i + oddColumn j : ℤ) : ℚ)⁻¹)).rank = n := by
  constructor
  · intro i j
    exact NativeCauchy.base_odd _ ⟨i.val + (j.val : ℤ), by unfold evenRow oddColumn; ring⟩
  · let x (i : Fin n) : ℚ := evenRow i
    let y (j : Fin n) : ℚ := -(oddColumn j : ℚ)
    have shape : Matrix.of (fun i j : Fin n => ((evenRow i + oddColumn j : ℤ) : ℚ)⁻¹) = kernel x y := by
      ext i j
      simp [kernel, x, y]
    rw [shape]
    apply rank
    · intro a b h
      change (evenRow a : ℚ) = evenRow b at h
      have hz : evenRow a = evenRow b := by exact_mod_cast h
      apply Fin.ext
      unfold evenRow at hz
      omega
    · intro a b h
      have hz : oddColumn a = oddColumn b := by
        exact_mod_cast (neg_inj.mp h : (oddColumn a : ℚ) = oddColumn b)
      apply Fin.ext
      unfold oddColumn at hz
      omega
    · intro i j
      have left : 0 ≤ x i := by dsimp [x, evenRow]; positivity
      have right : y j < 0 := by dsimp [y, oddColumn]; push_cast; linarith [Nat.cast_nonneg (α := ℚ) j.val]
      linarith

#print axioms rank
#print axioms example_all

end Paper7.PermissionCauchy
