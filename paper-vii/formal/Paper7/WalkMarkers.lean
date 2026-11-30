import Paper7.BooleanTop

/-! The full Boolean marker coefficient selects exactly the walks whose
arrival list visits every vertex; multiplicity in an arrival is removed. -/

namespace Paper7.WalkMarkers

open MvPolynomial
open scoped BigOperators Classical

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]

noncomputable def mask (d : I →₀ ℕ) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if d i=0 then 0 else 1)

theorem canonical_monomial (d : I →₀ ℕ) (r : R) :
    BooleanMultilinear.linearize (monomial d r)=monomial (mask d) r := by
  rw [BooleanMultilinear.linearize_monomial,monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply congrArg (C r*·)
  apply Finset.prod_congr rfl
  intro i _
  change (if d i=0 then 1 else X i)=X i^(if d i=0 then 0 else 1)
  split_ifs <;> simp

omit [DecidableEq I] in
theorem full_mask_iff (d : I →₀ ℕ) : mask d=BoxTop.exponent 1 ↔ ∀ i,d i≠0 := by
  constructor
  · intro h i hi
    have hh := congrArg (fun a : I →₀ ℕ => a i) h
    simp [mask,hi] at hh
  · intro h
    ext i
    simp [mask,h i]

theorem top_monomial (d : I →₀ ℕ) (r : R) :
    coeff (BoxTop.exponent 1) (BooleanMultilinear.linearize (monomial d r))=
      if ∀ i,d i≠0 then r else 0 := by
  rw [canonical_monomial,coeff_monomial]
  simp only [full_mask_iff]

omit [Fintype I] in
theorem arrival_support {A : Type} [Fintype A] (p : A → I) (v : I) :
    (∑ i, Finsupp.single (p i) 1) v≠0 ↔ ∃ i,p i=v := by
  simp [Finsupp.single_apply]

theorem top_arrivals {A : Type} [Fintype A] (p : A → I) (r : R) :
    coeff (BoxTop.exponent 1)
      (BooleanMultilinear.linearize (C r*∏ i, (X (p i) : MvPolynomial I R)))=
      if Function.Surjective p then r else 0 := by
  have he : C r*∏ i, (X (p i) : MvPolynomial I R)=
      monomial (∑ i, Finsupp.single (p i) 1) r := by
    simpa only [X] using (monomial_sum_index Finset.univ (fun i => Finsupp.single (p i) 1) r).symm
  rw [he,top_monomial]
  simp only [arrival_support,Function.Surjective]

#print axioms canonical_monomial
#print axioms top_monomial
#print axioms arrival_support
#print axioms top_arrivals

end Paper7.WalkMarkers
