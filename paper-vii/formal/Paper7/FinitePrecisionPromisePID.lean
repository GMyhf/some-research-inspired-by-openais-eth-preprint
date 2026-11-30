import Paper7.FinitePrecisionPromiseConductor
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.EuclideanDomain.Int

/-! The actual odd-localized integer ring is a dyadic PID.
Every nonzero coefficient is associated to an explicit power of two. -/

namespace Paper7.PromisePrecision

open TruncatedProbeMenu (Base oddDenominators reduce)

theorem odd_regular : oddDenominators≤nonZeroDivisors ℤ := by
  intro z hz
  apply mem_nonZeroDivisors_of_ne_zero
  rintro rfl
  change (0:ℤ).natAbs.Coprime 2 at hz
  norm_num at hz

instance : IsDomain Base := IsLocalization.isDomain_of_le_nonZeroDivisors Base odd_regular

instance : IsPrincipalIdealRing Base where
  principal I := by
    let φ:=algebraMap ℤ Base
    obtain ⟨n,hn⟩:=(IsPrincipalIdealRing.principal (I.comap φ)).principal
    have h:=IsLocalization.map_comap oddDenominators Base I
    change (I.comap φ).map φ=I at h
    change I.comap φ=Ideal.span {n} at hn
    rw [hn,Ideal.map_span,Set.image_singleton] at h
    exact ⟨φ n,h.symm⟩

theorem two_pow_ne_zero (a:ℕ) : (2:Base)^a≠0 := by
  have hi:=IsLocalization.injective Base odd_regular
  have h : (algebraMap ℤ Base) ((2:ℤ)^a)≠(algebraMap ℤ Base) 0 := fun he=> (by positivity : (2:ℤ)^a≠0) (hi he)
  simpa only [map_pow,map_zero,map_ofNat] using h

theorem int_power_associated (z:ℤ) (hz:z≠0) : Associated ((2:Base)^(z.natAbs.factorization 2)) (z:Base) := by
  let n:=z.natAbs
  have hn : n≠0 := Int.natAbs_ne_zero.mpr hz
  let q : ℕ:=ordCompl[2] n
  let d : oddDenominators := ⟨(q:ℤ),by
    change (q:ℤ).natAbs.Coprime 2
    simpa only [Int.natAbs_natCast] using (Nat.coprime_ordCompl Nat.prime_two hn).symm⟩
  have hq : IsUnit (q:Base) := by
    simpa only [d,eq_intCast,Int.cast_natCast] using IsLocalization.map_units Base d
  obtain ⟨v,hv⟩:=hq
  have he : (2:Base)^(n.factorization 2)*(v:Base)=(n:Base) := by
    rw [hv]
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun j:ℕ=>(j:Base)) (Nat.ordProj_mul_ordCompl_eq_self n 2)
  rcases Int.natAbs_eq z with h|h
  · have hc : (z:Base)=(n:Base) := by simpa only [n,Int.cast_natCast] using congrArg (fun j:ℤ=>(j:Base)) h
    exact ⟨v,he.trans hc.symm⟩
  · have hc : (z:Base)=-(n:Base) := by simpa only [n,Int.cast_natCast,Int.cast_neg] using congrArg (fun j:ℤ=>(j:Base)) h
    exact ⟨-v,by rw [Units.val_neg,mul_neg,he,hc]⟩

theorem base_power_associated (z:Base) (hz:z≠0) : ∃b:ℕ,Associated ((2:Base)^b) z := by
  obtain ⟨⟨n,d⟩,hn⟩:=IsLocalization.surj oddDenominators z
  have h : z*algebraMap ℤ Base (d:ℤ)=(n:Base) := by simpa only [eq_intCast] using hn
  obtain ⟨v,hv⟩:=IsLocalization.map_units Base d
  have hzn : Associated z (n:Base) := ⟨v,by rw [hv];exact h⟩
  have hne : n≠0 := by
    rintro rfl
    rw [Int.cast_zero] at hzn
    exact hz ((associated_zero_iff_eq_zero _).mp hzn)
  exact ⟨_,(int_power_associated n hne).trans hzn.symm⟩

theorem divided_coordinate (t a:ℕ) (z:Base) :
    (2:Base)^t∣2^a*z ↔ (2:Base)^(t-a)∣z := by
  by_cases h:t≤a
  · simp only [Nat.sub_eq_zero_of_le h,pow_zero,one_dvd,iff_true]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
  · have ha : a≤t := by omega
    conv_lhs => lhs; rw [←Nat.add_sub_of_le ha,pow_add]
    exact mul_dvd_mul_iff_left (two_pow_ne_zero a)

#print axioms base_power_associated
#print axioms divided_coordinate

end Paper7.PromisePrecision
