import Paper7.AlgebraGenerators
import Paper7.AlgebraTriangle
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Detect the minimum number of generators of a strictly diagonal image
by factoring an identity over the residue field. The diagonal entries may
all vanish under residue reduction. -/

namespace Paper7.AlgebraCapacity

open scoped BigOperators

/-- If annihilating a nonzero ring element forces zero residue, the internal
column generator count bounds the order of any strict nonzero diagonal. -/
theorem strict_diagonal_bound {R K : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (hunit : ∀ x, φ x ≠ 0 → IsUnit x)
    {n h d : ℕ} (hideal : ∀ I : Ideal R, GeneratedByIndex I (Fin d))
    (L : Matrix (Fin n) (Fin h) R) (B : Matrix (Fin h) (Fin n) R)
    (hoff : ∀ i j, i ≠ j → cutValue L B i j = 0)
    (hon : ∀ i, cutValue L B i i ≠ 0) : n ≤ h * d := by
  classical
  let v (j : Fin n) := fun s => B s j
  let M := Submodule.span R (Set.range v)
  obtain ⟨g, hg, hs⟩ := submodule_generators_of_ideal_generators d hideal h M
  choose c hc using fun t => (Submodule.mem_span_range_iff_exists_fun R).mp (hg t)
  choose b hb using fun j => hs (v j) (Submodule.subset_span (Set.mem_range_self j))
  let C : Matrix (Fin n) (Fin h × Fin d) R := fun j t => c t j
  let U : Matrix (Fin h × Fin d) (Fin n) R := fun t j => b j t
  let G : Matrix (Fin h) (Fin h × Fin d) R := fun s t => g t s
  have hBC : B * C = G := by
    ext s t
    simpa [Matrix.mul_apply, C, G, v, Finset.sum_apply, smul_eq_mul, mul_comm]
      using congrFun (hc t) s
  have hGU : G * U = B := by
    ext s j
    simpa [Matrix.mul_apply, G, U, v, Finset.sum_apply, smul_eq_mul, mul_comm]
      using congrFun (hb j).symm s
  let a (i : Fin n) := cutValue L B i i
  have hZ : L * B = Matrix.diagonal a := by
    ext i j
    by_cases he : i = j
    · subst j; simp [a, cutValue, Matrix.mul_apply]
    · simpa [Matrix.diagonal_apply, he, cutValue, Matrix.mul_apply] using hoff i j he
  have hstab : Matrix.diagonal a * (C * U) = Matrix.diagonal a := by
    calc
      _ = L * ((B * C) * U) := by rw [← hZ, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = _ := by rw [hBC, hGU, hZ]
  have hid : C.map φ * U.map φ = 1 := by
    rw [← Matrix.map_mul]
    ext i j
    have hz := congrFun (congrFun hstab i) j
    rw [Matrix.diagonal_mul] at hz
    let δ : R := if i = j then 1 else 0
    have hδ : a i * ((C * U) i j - δ) = 0 := by
      rw [mul_sub, sub_eq_zero, hz]
      by_cases h : i = j <;> simp [δ, h]
    have hr : φ ((C * U) i j - δ) = 0 := by
      by_contra hn
      have hh := (hunit _ hn).mul_left_injective
      exact hon i (hh (by simpa using hδ : a i * _ = 0 * _))
    have hres := sub_eq_zero.mp ((map_sub φ _ _).symm.trans hr)
    by_cases hij : i = j <;> simp_all [Matrix.map_apply, Matrix.one_apply, δ]
  have hbnd := (Matrix.rank_mul_le_left (C.map φ) (U.map φ)).trans
    (Matrix.rank_le_card_width (C.map φ))
  simpa [hid] using hbnd

#print axioms strict_diagonal_bound

end Paper7.AlgebraCapacity
