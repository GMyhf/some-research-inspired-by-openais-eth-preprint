import Paper7.IntegralRegisterScale
import Paper7.IntegralSharedBinary
import Paper7.NativeIntegralHeight

/-! N5's conditional alternatives on the same actual shared circuit.
The output is a genuine binary circuit over F2; its free-leaf arithmetic
cost is at most three times the original weighted binary operation count. -/

namespace Paper7.IntegralShared

open SharedCircuit NativeIntegral MvPolynomial TreeDescent

variable {I : Type}

theorem ops_scaled {n : ℕ} (p : Program (Gate I ℚ) n) (a : Fin n → ℤ) :
    ops (scaled p a) = ops p := by
  induction p with
  | empty => rfl
  | push p g ih => cases g <;> simp [scaled,ops,Gate.scaled,Gate.ops,ih]

theorem ops_lift {n : ℕ} (p : Program (Gate I ℚ) n) (h : Integral p) :
    ops (lift p h) = ops p := by
  have hh := ops_map O.subtype (lift p h)
  rw [lift_map] at hh
  exact hh.symm

noncomputable def reduced {n : ℕ} (p : Program (Gate I ℚ) n)
    (a : Fin n → ℤ) (h : Legal p a) : Program (Gate I (ZMod 2)) n :=
  map residue (integralScaled p a h)

theorem reduced_polynomial {n p : ℕ} (hp : 0 < p)
    (source : Program (Gate I ℚ) n) (a : Fin n → ℤ) (h : Legal source a)
    (i : Fin n) (hi : a i = 0) (Z : MvPolynomial I ℤ)
    (congruent : Congruent p (polynomial source i) Z) :
    polynomial (reduced source a h) i = MvPolynomial.map (Int.castRingHom (ZMod 2)) Z := by
  rw [reduced,polynomial_naturality]
  apply coefficient_reduction hp _ Z
  rwa [output_scale_zero source a h i hi]

theorem integral_polynomial {n p : ℕ} (hp : 0 < p)
    (source : Program (Gate I ℚ) n) (h : Integral source)
    (i : Fin n) (Z : MvPolynomial I ℤ)
    (congruent : Congruent p (polynomial source i) Z) :
    polynomial (map residue (lift source h)) i =
      MvPolynomial.map (Int.castRingHom (ZMod 2)) Z := by
  rw [polynomial_naturality]
  apply coefficient_reduction hp _ Z
  rwa [←polynomial_naturality,lift_map]

theorem actual_reduced_circuit {n p : ℕ} (hp : 0 < p)
    (source : Program (Gate I ℚ) n) (a : Fin n → ℤ) (h : Legal source a)
    (i : Fin n) (hi : a i = 0) (Z : MvPolynomial I ℤ)
    (congruent : Congruent p (polynomial source i) Z) :
    (output (reduced source a h) i).evalMap MvPolynomial.C MvPolynomial.X () =
      MvPolynomial.map (Int.castRingHom (ZMod 2)) Z ∧
    (output (reduced source a h) i).gates ≤ 3*ops source ∧
    (compile (reduced source a h)).length ≤ 5*n := by
  refine ⟨?_,?_,gate_count _⟩
  · rw [output_values]
    exact reduced_polynomial hp source a h i hi Z congruent
  · have hc := output_gates (reduced source a h) i
    simpa only [reduced,ops_map,integralScaled,ops_lift,ops_scaled] using hc

theorem actual_integral_circuit {n p : ℕ} (hp : 0 < p)
    (source : Program (Gate I ℚ) n) (h : Integral source)
    (i : Fin n) (Z : MvPolynomial I ℤ)
    (congruent : Congruent p (polynomial source i) Z) :
    (output (map residue (lift source h)) i).evalMap MvPolynomial.C MvPolynomial.X () =
      MvPolynomial.map (Int.castRingHom (ZMod 2)) Z ∧
    (output (map residue (lift source h)) i).gates ≤ 3*ops source := by
  refine ⟨?_,?_⟩
  · rw [output_values]
    exact integral_polynomial hp source h i Z congruent
  · simpa only [ops_map,ops_lift] using output_gates (map residue (lift source h)) i

end Paper7.IntegralShared

#print axioms Paper7.IntegralShared.actual_reduced_circuit
#print axioms Paper7.IntegralShared.actual_integral_circuit
