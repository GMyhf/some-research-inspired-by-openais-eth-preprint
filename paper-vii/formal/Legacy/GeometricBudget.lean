import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

namespace GeometricBudget

open Matrix

/-- All possible left and right tests of one diagonal bilinear interface. -/
def universal {R I : Type*} [CommSemiring R] [Fintype I] (diag : I → R) :
    Matrix (I → R) (I → R) R :=
  Matrix.of fun u v => ∑ i, (u i * diag i) * v i

/-- A general entrywise numerical readout need not be linear:
the universal *readout table* restricts to the table under any local tests. -/
theorem factor_readout {R K I X Y : Type*} [CommSemiring R] [Fintype I] [DecidableEq I]
    (diag : I → R) (a : Matrix X I R) (b : Matrix I Y R) (readout : R → K) :
    ((a * diagonal diag * b).map readout) =
      ((universal diag).map readout).submatrix (fun x i => a x i) (fun y i => b i y) := by
  ext x y
  simp [universal, Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply]

/-- The universal readout bounds every factored table, also when tests repeat.
For finite Boolean readouts the extended rank here is ordinary field rank. -/
theorem universal_readout_bound {R K I X Y : Type*} [CommSemiring R] [Field K]
    [Fintype I] [DecidableEq I] (diag : I → R) (a : Matrix X I R)
    (b : Matrix I Y R) (readout : R → K) :
    ((a * diagonal diag * b).map readout).eRank ≤ ((universal diag).map readout).eRank := by
  rw [factor_readout]
  exact Matrix.eRank_submatrix_le _ _ _

/-- The universal numeric table recovers its diagonal profile on coordinate probes. -/
theorem universal_coordinate_tests {R I : Type*} [CommSemiring R] [Fintype I] [DecidableEq I]
    (diag : I → R) :
    (universal diag).submatrix (fun i => Pi.single i 1) (fun i => Pi.single i 1) =
      diagonal diag := by
  ext i j
  classical
  by_cases h : i = j
  · subst j
    simp [universal, Matrix.diagonal, Pi.single_apply, Matrix.of_apply, eq_comm]
  · simp [universal, Matrix.diagonal, Pi.single_apply, Matrix.of_apply, h, eq_comm]

/-- In Smith bases independent left and right observations multiply each
boundary coordinate by precisely the two corresponding diagonal entries. -/
theorem observation_coordinate {R I J : Type*} [CommSemiring R]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (left : I → R) (right : J → R) (boundary : Matrix I J R) (i : I) (j : J) :
    (diagonal left * boundary * diagonal right) i j =
      left i * boundary i j * right j := by simp

/-- The Gram-type kernel of independent inclusion columns is the matrix in
the intersection example after expanding its digit into square-free masks. -/
def incidence {I : Type*} [DecidableEq I] (K : Type*) [Zero K] [One K] (d : ℕ) :
    Matrix (Finset I) {s : Finset I // s.card = d} K :=
  Matrix.of fun x s => if s.val ⊆ x then 1 else 0

theorem incidence_weight_test {I K : Type*} [DecidableEq I] [Field K] (d : ℕ)
    (s t : {s : Finset I // s.card = d}) :
    incidence K d s.val t = if s = t then 1 else 0 := by
  classical
  have h : t.val ⊆ s.val ↔ s = t := by
    constructor
    · intro hs
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [s.property, t.property])).symm
    · rintro rfl
      exact fun _ hx => hx
  simp [incidence, h]

/-- The factorization gives the upper bound; restriction to the weight-d
slice is an identity and proves the matching lower bound over any field. -/
theorem intersection_kernel_rank {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (d : ℕ) :
    ((incidence (I := I) K d) * (incidence (I := I) K d)ᵀ).rank =
      Fintype.card {s : Finset I // s.card = d} := by
  classical
  let Z := incidence (I := I) K d
  let p : {s : Finset I // s.card = d} → Finset I := Subtype.val
  have hId : (Z * Zᵀ).submatrix p p = 1 := by
    ext s t
    simp [Z, p, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      incidence_weight_test, Matrix.one_apply]
  apply le_antisymm ((Matrix.rank_mul_le_left Z Zᵀ).trans (Matrix.rank_le_card_width Z))
  let A := (Z * Zᵀ).submatrix p id
  have h₁ : A.rank ≤ (Z * Zᵀ).rank :=
    Matrix.rank_submatrix_le p (Equiv.refl _) (Z * Zᵀ)
  have h₂ : (Aᵀ.submatrix p id).rank ≤ Aᵀ.rank :=
    Matrix.rank_submatrix_le p (Equiv.refl _) Aᵀ
  have hEq : Aᵀ.submatrix p id = ((Z * Zᵀ).submatrix p p)ᵀ := rfl
  rw [hEq, hId, Matrix.transpose_one, Matrix.rank_one, Matrix.rank_transpose] at h₂
  exact h₂.trans h₁

end GeometricBudget

#print axioms GeometricBudget.factor_readout
#print axioms GeometricBudget.universal_readout_bound
#print axioms GeometricBudget.universal_coordinate_tests
#print axioms GeometricBudget.observation_coordinate
#print axioms GeometricBudget.incidence_weight_test
#print axioms GeometricBudget.intersection_kernel_rank
