import Paper7.FeatureInterfaceUniform

namespace Paper7.FeatureInterface
open TreeDescent MvPolynomial PolynomialBounds
variable {K : Type} [Field K]
variable {Class : ℕ → Type} {r : ℕ → ℕ} {counts : ∀ N, (Fin (r N) → Bool) → K}

/-- A variable/constant projection uses the actual zero-gate wiring;
there is no substitution fee in this original special case of U2. -/
theorem no_polynomial_projection (h : Implementation Class r counts) (bounds : UniformBounds h)
    {I : ℕ → Type} (pin : ∀ N, Fin (r N)×Bool → Wire K (I N))
    (B : ℕ → ℝ) (lower : ∀ N, LowerReal
      (ArithmeticProjection.project (pin N) (weightedPolynomial (counts N))) (B N))
    (hard : Superpolynomial B) :
    ¬ ∃ run : ∀ N, Class N, Bounded (fun N => h.time N (run N)) := by
  apply no_polynomial_realization h bounds (fun N => .wiring (pin N)) (fun _ => 0)
    (fun _ => le_rfl) (const 0) B
  · exact lower
  · exact hard

/-- The lower bound may be placed directly on the independent literal
polynomial over precisely the same field. -/
theorem no_polynomial_weighted (h : Implementation Class r counts) (bounds : UniformBounds h)
    (B : ℕ → ℝ) (lower : ∀ N, LowerReal (weightedPolynomial (counts N)) (B N))
    (hard : Superpolynomial B) :
    ¬ ∃ run : ∀ N, Class N, Bounded (fun N => h.time N (run N)) := by
  apply no_polynomial_projection h bounds (fun _ => Sum.inl) B
  · intro N
    simpa only [ArithmeticProjection.identity] using lower N
  · exact hard

end Paper7.FeatureInterface
#print axioms Paper7.FeatureInterface.no_polynomial_projection
#print axioms Paper7.FeatureInterface.no_polynomial_weighted
