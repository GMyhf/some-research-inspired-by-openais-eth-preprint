import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

namespace NativeGeometry

open MvPolynomial

variable {σ ι F : Type*} [Field F] [Fintype ι]

/-- The domain determines formal polynomials, not only Boolean functions. -/
def PolynomialDetermining (D : Set (σ → F)) : Prop :=
  ∀ p : MvPolynomial σ F, (∀ x ∈ D, eval x p = 0) → p = 0

/-- A finite collection of polynomial zero sets cannot cover a determining
domain unless one of the defining polynomials is zero. -/
theorem zero_set_cover_has_zero
    (D : Set (σ → F)) (hD : PolynomialDetermining D)
    (p : ι → MvPolynomial σ F)
    (hcover : ∀ x ∈ D, ∃ i, eval x (p i) = 0) :
    ∃ i, p i = 0 := by
  classical
  by_contra h
  have hn : ∀ i, p i ≠ 0 := by
    intro i hi
    exact h ⟨i, hi⟩
  have hne : (∏ i, p i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  apply hne
  apply hD
  intro x hx
  obtain ⟨i, hi⟩ := hcover x hx
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- The finite algebraic certificate used by the adaptive-trace theorem.
The written execution lemma establishes the displayed coverage relation. -/
theorem exists_formal_branch
    (D : Set (σ → F)) (hD : PolynomialDetermining D)
    (H : MvPolynomial σ F) (A B : ι → MvPolynomial σ F)
    (hcorrect : ∀ x ∈ D, ∃ i,
      eval x (A i) = eval x H * eval x (B i)) :
    ∃ i, A i = H * B i := by
  obtain ⟨i, hi⟩ := zero_set_cover_has_zero D hD
    (fun i => A i - H * B i) (by
      intro x hx
      obtain ⟨i, hi⟩ := hcorrect x hx
      exact ⟨i, by simp [hi]⟩)
  exact ⟨i, sub_eq_zero.mp hi⟩

/-- A correct rational trace induces the same certificate after clearing
its nonzero value denominator at each realized input. -/
theorem exists_formal_rational_branch
    (D : Set (σ → F)) (hD : PolynomialDetermining D)
    (H : MvPolynomial σ F) (A B : ι → MvPolynomial σ F)
    (hcorrect : ∀ x ∈ D, ∃ i,
      eval x (B i) ≠ 0 ∧ eval x (A i) / eval x (B i) = eval x H) :
    ∃ i, A i = H * B i := by
  apply exists_formal_branch D hD H A B
  intro x hx
  obtain ⟨i, hb, hi⟩ := hcorrect x hx
  exact ⟨i, (div_eq_iff hb).mp hi⟩

end NativeGeometry

#print axioms NativeGeometry.zero_set_cover_has_zero
#print axioms NativeGeometry.exists_formal_branch
#print axioms NativeGeometry.exists_formal_rational_branch
