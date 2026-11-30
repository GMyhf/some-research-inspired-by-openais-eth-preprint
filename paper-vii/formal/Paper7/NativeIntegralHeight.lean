import Paper7.NativeIntegralCriterion
import Paper7.SharedCircuit

/-! The coefficient-height alternative is a statement about every formal
coefficient. It does not replace that obligation by a specialized count. -/

namespace Paper7.NativeIntegral

open MvPolynomial

variable {I : Type*}

def Congruent (p : ℕ) (P : MvPolynomial I ℚ) (Z : MvPolynomial I ℤ) : Prop :=
  ∀ m, ∃ e : O, coeff m P-((coeff m Z : ℤ) : ℚ) = (2 : ℚ)^p*(e : ℚ)

theorem height_exact {p H : ℕ} (hH : 0 < H)
    (P : MvPolynomial I ℚ) (Z : MvPolynomial I ℤ)
    (clears : ∀ m, ∃ z : ℤ, (z : ℚ) = (H : ℚ)*coeff m P)
    (congruent : Congruent p P Z)
    (height : ∀ m, |(H : ℚ)*(coeff m P-((coeff m Z : ℤ) : ℚ))| <
      (2 : ℚ)^(p+padicValNat 2 H)) :
    P = MvPolynomial.map (Int.castRingHom ℚ) Z := by
  ext m
  obtain ⟨z,hz⟩ := clears m
  have integer : ((z-(H : ℤ)*coeff m Z : ℤ) : ℚ) =
      (H : ℚ)*(coeff m P-((coeff m Z : ℤ) : ℚ)) := by
    push_cast
    rw [hz]
    ring
  have bound : (z-(H : ℤ)*coeff m Z).natAbs < 2^(p+padicValNat 2 H) := by
    have hb := height m
    rw [←integer] at hb
    have hb' : |z-(H : ℤ)*coeff m Z| < (2 : ℤ)^(p+padicValNat 2 H) := by exact_mod_cast hb
    apply Int.ofNat_lt.mp
    simpa only [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using hb'
  have he := coefficient_zero hH integer (congruent m) bound
  rw [coeff_map]
  exact sub_eq_zero.mp he

theorem coefficient_reduction {p : ℕ} (hp : 0 < p)
    (P : MvPolynomial I O) (Z : MvPolynomial I ℤ)
    (congruent : Congruent p (MvPolynomial.map O.subtype P) Z) :
    MvPolynomial.map residue P = MvPolynomial.map (Int.castRingHom (ZMod 2)) Z := by
  ext m
  obtain ⟨e,he⟩ := congruent m
  have ho : coeff m P-((coeff m Z : ℤ) : O) = (2 : O)^p*e := by
    apply Subtype.ext
    change O.subtype (coeff m P-((coeff m Z : ℤ) : O)) =
      O.subtype ((2 : O)^p*e)
    rw [map_sub,map_intCast,map_mul,map_pow,map_ofNat]
    simpa only [coeff_map] using he
  have hr := congrArg residue ho
  have powzero : (0 : ZMod 2)^p = 0 := zero_pow (Nat.ne_of_gt hp)
  rw [map_sub,map_intCast,map_mul,map_pow,residue_two,powzero,zero_mul] at hr
  simp only [coeff_map]
  exact sub_eq_zero.mp hr

theorem extension_reduction {p : ℕ} (hp : 0 < p)
    (P : MvPolynomial I O) (Z : MvPolynomial I ℤ)
    (congruent : Congruent p (MvPolynomial.map O.subtype P) Z)
    {K : Type*} [CommRing K] (f : ZMod 2 →+* K) :
    MvPolynomial.map (f.comp residue) P =
      MvPolynomial.map (Int.castRingHom K) Z := by
  have h := congrArg (MvPolynomial.map f) (coefficient_reduction hp P Z congruent)
  have hf : f.comp (Int.castRingHom (ZMod 2)) = Int.castRingHom K := by
    ext z
    simp
  simpa only [MvPolynomial.map_map,hf] using h

end Paper7.NativeIntegral

#print axioms Paper7.NativeIntegral.height_exact
#print axioms Paper7.NativeIntegral.coefficient_reduction
