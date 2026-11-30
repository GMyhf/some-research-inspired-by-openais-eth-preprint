import Paper7.AlgebraOddLocal
import Paper7.FinitePrecisionPromiseBase

/-! The actual odd-localized order inside Q, its residue map, and the
valuation inequalities used by the register-scaling alternative in N5. -/

namespace Paper7.NativeIntegral

open NativeCauchy TruncatedProbeMenu

theorem val_of_mem {x : ℚ} (hx : x ∈ O) : 0 ≤ padicValRat 2 x := by
  by_cases hz : x = 0
  · simp [hz]
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨⟨n,d⟩,hd⟩ := IsLocalization.surj oddDenominators u
  have dn : (d : ℤ) ≠ 0 := by
    intro he
    have hh := d.property
    change (d : ℤ).natAbs.Coprime 2 at hh
    simp [he] at hh
  have dq : ((d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast dn
  have de : padicValRat 2 ((d : ℤ) : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt]
    rw [padicValNat.eq_zero_of_not_dvd
      (Nat.prime_two.coprime_iff_not_dvd.mp d.property.symm)]
    rfl
  have he : rationalMap u * ((d : ℤ) : ℚ) = (n : ℚ) := by
    simpa only [map_mul,eq_intCast,map_intCast] using congrArg rationalMap hd
  have hv := congrArg (padicValRat 2) he
  rw [padicValRat.mul hz dq,de,padicValRat.of_int] at hv
  omega

theorem mem_iff_val (x : ℚ) : x ∈ O ↔ 0 ≤ padicValRat 2 x :=
  ⟨val_of_mem,of_val⟩

noncomputable def orderEquiv : Base ≃+* O :=
  RingEquiv.ofBijective rationalMap.rangeRestrict
    ⟨fun _ _ h => rationalMap_injective (congrArg Subtype.val h),
      rationalMap.rangeRestrict_surjective⟩

noncomputable def residue : O →+* ZMod 2 :=
  (show Base →+* ZMod 2 from reduce 1).comp orderEquiv.symm.toRingHom

theorem residue_two : residue (2 : O) = 0 := by
  rw [map_ofNat]
  decide

theorem val_zpow (a : ℤ) : padicValRat 2 ((2 : ℚ)^a) = a := by
  cases a with
  | ofNat a =>
    change padicValRat 2 ((2 : ℚ)^(a : ℤ)) = (a : ℤ)
    rw [zpow_natCast,padicValRat.pow (by norm_num : (2 : ℚ) ≠ 0),
      show padicValRat 2 (2 : ℚ) = 1 from padicValRat.self (by decide),mul_one]
  | negSucc a =>
    rw [zpow_negSucc,padicValRat.inv,
      padicValRat.pow (by norm_num : (2 : ℚ) ≠ 0)]
    rw [show padicValRat 2 (2 : ℚ) = 1 from padicValRat.self (by decide),mul_one]
    omega

theorem scaled_mem {c : ℚ} (a : ℤ)
    (h : c ≠ 0 → 0 ≤ padicValRat 2 c + a) : (2 : ℚ)^a * c ∈ O := by
  by_cases hz : c = 0
  · simp [hz]
  apply of_val
  rw [padicValRat.mul (zpow_ne_zero _ (by norm_num)) hz,val_zpow]
  have hh := h hz
  omega

theorem coefficient_divisible {p : ℕ} {H : ℕ} (hH : 0 < H)
    {x : ℚ} {z : ℤ} (integer : (z : ℚ) = (H : ℚ)*x)
    (congruent : ∃ e : O, x = (2 : ℚ)^p*(e : ℚ)) :
    (2 : ℤ)^(p+padicValNat 2 H) ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨e,he⟩ := congruent
  have zn : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  have hn : (H : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hH
  have xn : x ≠ 0 := by intro hx; simp [hx] at integer; exact hz integer
  have en : (e : ℚ) ≠ 0 := by intro hh; rw [he,hh,mul_zero] at xn; exact xn rfl
  have hv := congrArg (padicValRat 2) integer
  rw [padicValRat.of_int,padicValRat.mul hn xn,padicValRat.of_nat,
    he,padicValRat.mul (by positivity) en,
    padicValRat.pow (by norm_num : (2 : ℚ) ≠ 0),
    show padicValRat 2 (2 : ℚ) = 1 from padicValRat.self (by decide)] at hv
  simp only [mul_one] at hv
  have ev := val_of_mem e.property
  apply (padicValInt_dvd_iff _ _).mpr
  refine Or.inr ?_
  have bound : (p : ℤ)+(padicValNat 2 H : ℤ) ≤ (padicValInt 2 z : ℤ) := calc
    _ ≤ (padicValNat 2 H : ℤ)+((p : ℤ)+padicValRat 2 (e : ℚ)) := by omega
    _ = (padicValInt 2 z : ℤ) := hv.symm
  exact_mod_cast bound

theorem coefficient_zero {p H : ℕ} (hH : 0 < H) {x : ℚ} {z : ℤ}
    (integer : (z : ℚ) = (H : ℚ)*x)
    (congruent : ∃ e : O, x = (2 : ℚ)^p*(e : ℚ))
    (height : z.natAbs < 2^(p+padicValNat 2 H)) : x = 0 := by
  have hz : z = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (coefficient_divisible hH integer congruent) (by simpa using height)
  have hn : (H : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hH
  rw [hz,Int.cast_zero] at integer
  exact (mul_eq_zero.mp integer.symm).resolve_left hn

end Paper7.NativeIntegral

#print axioms Paper7.NativeIntegral.coefficient_zero
#print axioms Paper7.NativeIntegral.scaled_mem
