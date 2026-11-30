import Paper7.NativeIntegralReduction
import Paper7.MainSuppliedAlgebra

/-! Basis expansion of the same reduced circuit, with the actual public
multiplication table. Every intermediate coordinate vector is shared. -/

namespace Paper7.IntegralShared

open SharedCircuit NativeIntegral MvPolynomial TreeDescent

variable {I K : Type} [CommRing K] [Algebra (ZMod 2) K]

theorem map_identity {R : Type*} {n : ℕ} (q : Program (Gate I R) n) : map id q = q := by
  induction q with
  | empty => rfl
  | push q g ih => cases g <;> simp [map,Gate.map,ih]

noncomputable def extended {n : ℕ} (source : Program (Gate I ℚ) n)
    (a : Fin n → ℤ) (h : Legal source a) : Program (Gate I K) n :=
  map (algebraMap (ZMod 2) K) (reduced source a h)

theorem extension_polynomial {n p : ℕ} (hp : 0 < p)
    (source : Program (Gate I ℚ) n) (a : Fin n → ℤ) (h : Legal source a)
    (i : Fin n) (hi : a i = 0) (Z : MvPolynomial I ℤ)
    (congruent : Congruent p (polynomial source i) Z) :
    polynomial (extended (K:=K) source a h) i = MvPolynomial.map (Int.castRingHom K) Z := by
  rw [extended,polynomial_naturality,reduced_polynomial hp source a h i hi Z congruent,
    MvPolynomial.map_map]
  have hf : (algebraMap (ZMod 2) K).comp (Int.castRingHom (ZMod 2)) = Int.castRingHom K := by
    ext z
    simp
  rw [hf]

noncomputable def coordinates {n e : ℕ} (b : Module.Basis (Fin e) (ZMod 2) K)
    (source : Program (Gate I ℚ) n) (a : Fin n → ℤ) (h : Legal source a) (i : Fin n) :=
  MainSupplied.denseCompile b (output (extended (K:=K) source a h) i)

theorem coordinate_gates {n e : ℕ} (b : Module.Basis (Fin e) (ZMod 2) K) (he : 0 < e)
    (source : Program (Gate I ℚ) n) (a : Fin n → ℤ) (h : Legal source a) (i : Fin n) :
    (coordinates b source a h i).gates ≤ 12*e^3*ops source := by
  have hd := MainSupplied.dense_gates b he (output (extended (K:=K) source a h) i)
  have hb := output_gates (extended (K:=K) source a h) i
  have ho : ops (extended (K:=K) source a h) = ops source := by
    simp only [extended,reduced,ops_map,integralScaled,ops_lift,ops_scaled]
  rw [ho] at hb
  change (MainSupplied.denseCompile b _).gates ≤ _
  calc
    _ ≤ 4*e^3*(output (extended (K:=K) source a h) i).gates := hd
    _ ≤ 4*e^3*(3*ops source) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

theorem coordinate_values {n p e : ℕ} (b : Module.Basis (Fin e) (ZMod 2) K)
    (hp : 0 < p) (source : Program (Gate I ℚ) n) (a : Fin n → ℤ) (h : Legal source a)
    (i : Fin n) (hi : a i = 0) (Z : MvPolynomial I ℤ)
    (congruent : Congruent p (polynomial source i) Z) (x : I → K) (j : Fin e) :
    (coordinates b source a h i).evalMap (RingHom.id (ZMod 2))
      (fun t => b.repr (x t.1) t.2) ((),j) =
      b.repr (MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom K) Z)) j := by
  rw [coordinates,MainSupplied.dense_correct,output_values]
  change b.repr (values (map id (extended (K:=K) source a h)) x i) j = _
  rw [map_identity,←polynomial_eval,
    extension_polynomial hp source a h i hi Z congruent]

end Paper7.IntegralShared

#print axioms Paper7.IntegralShared.coordinate_values
#print axioms Paper7.IntegralShared.coordinate_gates
