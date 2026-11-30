import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Paper7.FiniteThreshold

namespace Paper7.ComparisonBoundary

open scoped BigOperators

variable {K : Type*} [Field K]

def matrix (n : ℕ) : Matrix (Fin n) (Fin n) K := fun i j => if (j ≤ i) then 1 else 0

theorem determinant (n : ℕ) : (matrix (K:=K) n).det=1 := by
  have ht : (matrix (K:=K) n).BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact if_neg (not_le.mpr (show i<j from hij))
  rw [Matrix.det_of_lowerTriangular _ ht]
  simp [matrix]

theorem unit (n : ℕ) : IsUnit (matrix (K:=K) n) := by
  rw [Matrix.isUnit_iff_isUnit_det,determinant]
  exact isUnit_one

theorem rank (n : ℕ) : (matrix (K:=K) n).rank=n := by
  simpa using Matrix.rank_of_isUnit (matrix (K:=K) n) (unit (K:=K) n)

theorem feature_dimensions (n k l : ℕ)
    (F : Matrix (Fin n) (Fin k) K) (T : Matrix (Fin k) (Fin l) K)
    (G : Matrix (Fin l) (Fin n) K) (h : matrix n=F*T*G) : n≤k ∧ n≤l := by
  have hn : n=(F*T*G).rank := by rw [← h,rank]
  constructor
  · calc
      n=(F*T*G).rank := hn
      _≤F.rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)
      _≤k := by simpa using Matrix.rank_le_card_width F
  · calc
      n=(F*T*G).rank := hn
      _≤(F*T).rank := Matrix.rank_mul_le_left _ _
      _≤l := by simpa using Matrix.rank_le_card_width (F*T)

/-- The lower bound is attained by the full state indicator coordinates. -/
theorem indicator_factorization (n : ℕ) :
    matrix (K:=K) n = (1 : Matrix (Fin n) (Fin n) K)*matrix n*1 := by simp

/-- The matrix is the actual comparison of all canonical p-bit values,
not an assumed rank profile on a restricted set of examples. -/
theorem word_comparison (p : ℕ) (a b : Fin p → Bool) :
    matrix (K:=K) (2^p) (FiniteThreshold.wordEquiv p a) (FiniteThreshold.wordEquiv p b)=
      if FiniteThreshold.number b≤FiniteThreshold.number a then 1 else 0 := rfl

theorem word_feature_dimensions (p k l : ℕ)
    (F : (Fin p → Bool) → Fin k → K) (T : Matrix (Fin k) (Fin l) K)
    (G : Fin l → (Fin p → Bool) → K)
    (h : ∀ a b, (if FiniteThreshold.number b≤FiniteThreshold.number a then (1:K) else 0)=
      ∑ i, ∑ j, F a i*T i j*G j b) : 2^p≤k ∧ 2^p≤l := by
  let e := FiniteThreshold.wordEquiv p
  apply feature_dimensions (2^p) k l (fun a => F (e.symm a)) T (fun j b => G j (e.symm b))
  ext a b
  have hh := h (e.symm a) (e.symm b)
  rw [← word_comparison] at hh
  have ha : FiniteThreshold.wordEquiv p (e.symm a)=a := e.apply_symm_apply a
  have hb : FiniteThreshold.wordEquiv p (e.symm b)=b := e.apply_symm_apply b
  rw [ha,hb] at hh
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact hh

#print axioms determinant
#print axioms rank
#print axioms feature_dimensions
#print axioms indicator_factorization
#print axioms word_feature_dimensions

end Paper7.ComparisonBoundary
