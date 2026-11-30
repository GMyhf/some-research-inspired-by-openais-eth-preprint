import Paper7.AlgebraIntegerSeparator
import Paper7.AlgebraPadicEvaluation

/-! Outside a genuine complex circuit border, every rational circuit
approximation is bounded by the 2-adic valuation of an integer obstruction,
with no bounds on intermediate values or scalar poles. -/

namespace Paper7.NativeTopology

open BalancedFactors SharedCircuit MvPolynomial EuclideanCuts

variable {J : Type} {m T : ℕ}

private theorem complex_outputs (u : J→(Fin m→₀ℕ)) (y : J→ℚ) (h : y∈coordinateOutputs ℚ m T u) :
    (fun j => (y j:ℂ))∈coordinateOutputs ℂ m T u := by
  obtain ⟨g,t,he⟩ := (parameterized u).mp h
  apply (parameterized u).mpr
  refine ⟨g,fun i => (t i:ℂ),fun j => ?_⟩
  rw [he]
  change (algebraMap ℚ ℂ) (aeval t _)=_
  rw [map_aeval]; rfl

private theorem rational_test (A : MvPolynomial J ℤ) (y : J→ℚ) (h : aeval (fun j => (y j:ℂ)) A=0) : aeval y A=0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_aeval,map_zero]
  exact h

/-- Every integral circuit separator limits every attained rational-coefficient
precision through the valuation of its own target value. -/
theorem separator_ceiling (u : J→(Fin m→₀ℕ)) (z : J→ℤ) (A : MvPolynomial J ℤ)
    (nonzero : eval z A≠0) (vanish : ∀v∈coordinateOutputs ℂ m T u,aeval v A=0)
    (p : ℕ) (y : J→ℚ) (hy : y∈coordinateOutputs ℚ m T u) (hc : ∀j,Congruent (y j) (z j:ℚ) p) :
    p≤padicValInt 2 (eval z A) := by
  have hd := evaluation_divisibility A z y p hc (rational_test A y (vanish _ (complex_outputs u y hy)))
  apply (padicValNat_dvd_iff_le (p:=2) (Int.natAbs_ne_zero.mpr nonzero)).mp
  simpa using Int.natAbs_dvd_natAbs.mpr hd

theorem finite_barrier (u : J→(Fin m→₀ℕ)) (z : J→ℤ)
    (outside : ¬Border (coordinateOutputs ℂ m T u) (fun j => (z j:ℂ))) :
    ∃A : MvPolynomial J ℤ,eval z A≠0 ∧ (∀v∈coordinateOutputs ℂ m T u,aeval v A=0) ∧
      ∀ (p : ℕ) (y : J→ℚ),y∈coordinateOutputs ℚ m T u → (∀j,Congruent (y j) (z j:ℚ) p) →
        (2:ℤ)^p ∣ eval z A := by
  obtain ⟨A,ha,hv⟩ := integer_separator u z outside
  refine ⟨A,ha,hv,fun p y hy hc => ?_⟩
  exact evaluation_divisibility A z y p hc (rational_test A y (hv _ (complex_outputs u y hy)))

/-- At a fixed gate budget the obstruction gives a finite integer ceiling
for every attained precision. -/
theorem valuation_ceiling (u : J→(Fin m→₀ℕ)) (z : J→ℤ)
    (outside : ¬Border (coordinateOutputs ℂ m T u) (fun j => (z j:ℂ))) :
    ∃A : MvPolynomial J ℤ,eval z A≠0 ∧
      ∀ (p : ℕ) (y : J→ℚ),y∈coordinateOutputs ℚ m T u → (∀j,Congruent (y j) (z j:ℚ) p) →
        p≤padicValInt 2 (eval z A) := by
  obtain ⟨A,ha,_,hA⟩ := finite_barrier u z outside
  refine ⟨A,ha,fun p y hy hc => ?_⟩
  have hd := hA p y hy hc
  apply (padicValNat_dvd_iff_le (p:=2) (Int.natAbs_ne_zero.mpr ha)).mp
  simpa using Int.natAbs_dvd_natAbs.mpr hd

#print axioms separator_ceiling
#print axioms finite_barrier
#print axioms valuation_ceiling

end Paper7.NativeTopology
