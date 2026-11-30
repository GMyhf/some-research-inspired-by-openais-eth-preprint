import Paper7.AlgebraMaskRank
import Paper7.AlgebraCanonicalRanks

/-! The universal word table realizes the full diagonal Smith profile at
every test precision. All operand words are available independently. -/

namespace Paper7.MaskRank

open AlgebraCapacity Filtered CanonicalLift
open scoped BigOperators Matrix

theorem numeric_split {R : Type*} [CommRing R] [Fintype R] (r : ℕ) (d : Fin r→R) :
    ∃ (L : Matrix (Fin r→R) (Fin r) R) (U : Matrix (Fin r) (Fin r→R) R)
      (Li : Matrix (Fin r) (Fin r→R) R) (Ui : Matrix (Fin r→R) (Fin r) R),
      Li*L=1 ∧ U*Ui=1 ∧ GeometricBudget.universal d=L*Matrix.diagonal d*U := by
  classical
  let L : Matrix (Fin r→R) (Fin r) R := fun u i => u i
  let Li : Matrix (Fin r) (Fin r→R) R := fun i u => if u=Pi.single i 1 then 1 else 0
  have hl : Li*L=1 := by
    ext i j
    simp [Matrix.mul_apply,Li,L,ite_mul,Pi.single_apply,Matrix.one_apply,eq_comm]
  refine ⟨L,Lᵀ,Li,Liᵀ,hl,by rw [←Matrix.transpose_mul,hl,Matrix.transpose_one],?_⟩
  ext u v
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,L,Matrix.transpose_apply]; rfl

theorem numeric_factor_iff {R S : Type*} [CommRing R] [CommRing S] [Fintype R] (φ : R→+*S)
    (r : ℕ) (d : Fin r→R) (k : ℕ) :
    Factors ((GeometricBudget.universal d).map φ) k ↔ Factors (Matrix.diagonal (fun i => φ (d i))) k := by
  classical
  obtain ⟨L,U,Li,Ui,hl,hu,hm⟩ := numeric_split r d
  have h₁ : Li.map φ*L.map φ=1 := by rw [←Matrix.map_mul,hl,Matrix.map_one _ (map_zero _) (map_one _)]
  have h₂ : U.map φ*Ui.map φ=1 := by rw [←Matrix.map_mul,hu,Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hm,Matrix.map_mul,Matrix.map_mul,Matrix.diagonal_map (map_zero φ)]
  exact split_iff _ _ _ _ h₁ h₂ _

theorem universal_profile {r P : ℕ} (s : Fin r→ℕ) (t : ℕ) (ht : 0<t) (hp : t≤P) :
    IsLeast {k | Factors ((GeometricBudget.universal (fun i => (2:ZMod (2^P))^s i)).map
      (ZMod.castHom (pow_dvd_pow 2 hp) (ZMod (2^t)))) k} (Nat.card {i // s i<t}) := by
  classical
  let f := ZMod.castHom (pow_dvd_pow 2 hp) (ZMod (2^t))
  let w := binaryWord t ht
  have hf : {k | Factors ((GeometricBudget.universal (fun i => (2:ZMod (2^P))^s i)).map f) k}=
      {k | Factors (Matrix.diagonal (fun i => (2:ZMod (2^t))^s i)) k} := by
    ext k
    simpa only [map_pow,map_ofNat] using numeric_factor_iff f r (fun i => (2:ZMod (2^P))^s i) k
  change IsLeast {k | Factors ((GeometricBudget.universal (fun i => (2:ZMod (2^P))^s i)).map f) k} _
  rw [hf]
  letI := principal_of_field_quotient 2 w.red w.onto w.kernel t w.truncates
  have h := diagonal_least w.red (coefficient_detect w) (fun i => (2:ZMod (2^t))^s i)
  simpa only [coefficient_visible w] using h

#print axioms numeric_split
#print axioms numeric_factor_iff
#print axioms universal_profile

end Paper7.MaskRank
