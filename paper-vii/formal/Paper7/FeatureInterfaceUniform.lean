import Paper7.FeatureInterfaceAcquisition

/-! U2's time obstruction is derived from the actual AL1 circuit of every
computation in the fixed, uniformly acquired implementation class. -/

namespace Paper7.FeatureInterface
open SharedCircuit TreeDescent MvPolynomial PolynomialBounds
variable {K : Type} [Field K]
variable {Class : ℕ → Type} {r : ℕ → ℕ} {counts : ∀ N, (Fin (r N) → Bool) → K}

theorem all_computations_bound (h : Implementation Class r counts)
    (bounds : UniformBounds h) {I : ℕ → Type} (producer : ∀ N, Circuit K (I N) (Fin (r N)×Bool))
    (k : ℕ → ℕ) (paid : ∀ N, (producer N).gates ≤ k N) (B : ℕ → ℝ)
    (lower : ∀ N, LowerReal (substitution (producer N) (weightedPolynomial (counts N))) (B N))
    (N : ℕ) (large : bounds.threshold ≤ N) (q : Class N) :
    B N ≤ envelope bounds.sizeC bounds.sizeD bounds.widthC (fun _ => h.time N q) k N := by
  let a := h.archive N q
  have actual := real_substitution_bound (k:=(k N : ℝ)) (Archive.meaning h.value a) (Archive.out a) (Archive.coordinate a)
    (counts N) (Archive.certified (h.certificate N q)) (producer N)
    (Nat.cast_le.mpr (paid N)) (lower N)
  rw [Archive.meaning_width,Fintype.card_fin] at actual
  have sz := bounds.sizes N large q
  have hw := exponential_width (bounds.width N large q)
  have cost := bounded_cost sz.1 sz.2.2 sz.2.1 hw
  have whole : bound (Archive.records a) (r N) (Archive.dimension a) (Archive.width a)+k N ≤
      envelope bounds.sizeC bounds.sizeD bounds.widthC (fun _ => h.time N q) k N :=
    Nat.add_le_add_right cost _
  have actual' : B N ≤ ((bound (Archive.records a) (r N) (Archive.dimension a) (Archive.width a)+k N : ℕ) : ℝ) := by
    simpa only [Nat.cast_add] using actual
  exact actual'.trans (Nat.cast_le.mpr whole)

/-- No polynomial-time realization exists in this fixed class. The
assumptions quantify over every class computation, not a selected trace,
and the feature circuit is constructed by AL1 rather than postulated. -/
theorem no_polynomial_realization (h : Implementation Class r counts) (bounds : UniformBounds h)
    {I : ℕ → Type} (producer : ∀ N, Circuit K (I N) (Fin (r N)×Bool))
    (k : ℕ → ℕ) (paid : ∀ N, (producer N).gates ≤ k N) (substitution_paid : Bounded k)
    (B : ℕ → ℝ) (lower : ∀ N, LowerReal (substitution (producer N)
      (weightedPolynomial (counts N))) (B N)) (hard : Superpolynomial B) :
    ¬ ∃ run : ∀ N, Class N, Bounded (fun N => h.time N (run N)) := by
  rintro ⟨run,time⟩
  apply not_polynomial_majorant hard
    (envelope_polynomial bounds.sizeC bounds.sizeD bounds.widthC time substitution_paid)
    bounds.threshold
  intro N large
  exact all_computations_bound h bounds producer k paid B lower N large (run N)

end Paper7.FeatureInterface

#print axioms Paper7.FeatureInterface.acquisition_is_paid
#print axioms Paper7.FeatureInterface.no_polynomial_realization
