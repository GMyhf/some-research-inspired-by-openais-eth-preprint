import Paper7.NativeMersenneRootKernel
import Paper7.AlgebraOddLocal

/-! The valuation criterion detects nonzero words in the original
localization's reduction. It applies to the same source coefficients
which are evaluated before or after finite reduction. -/
noncomputable section
namespace Paper7.NativeMersenne
open FinitePrecision NativeCauchy TruncatedProbeMenu
open scoped BigOperators

theorem base_order (z:Base):0≤padicValRat 2 (rationalMap z):=by
  by_cases hz:rationalMap z=0
  · simp [hz]
  obtain ⟨⟨n,d⟩,rel⟩:=IsLocalization.surj oddDenominators z
  have eq_: rationalMap z*((d:ℤ):ℚ)=(n:ℚ):=by
    simpa only [eq_intCast,map_mul,map_intCast] using congrArg rationalMap rel
  have hdo:Odd (d:ℤ):=Int.natAbs_odd.mp (Nat.coprime_two_right.mp d.property)
  have unit:=odd_int hdo
  have ord:0≤padicValRat 2 (n:ℚ):=by rw [padicValRat.of_int];exact Int.natCast_nonneg _
  rw [←eq_,padicValRat.mul hz (odd_nonzero unit),odd_order unit,add_zero] at ord;exact ord

theorem original_word {z:Base} (p:ℕ) (nz:rationalMap z≠0) (size:padicValRat 2 (rationalMap z)<(p:ℤ)):
    reduce p z≠0:=by
  intro zero
  obtain ⟨u,hu⟩:=(PromisePrecision.reduce_zero_iff p z).mp zero
  have eq_:=congrArg rationalMap hu
  simp only [map_mul,map_pow,map_ofNat] at eq_
  have un:rationalMap u≠0:=by rintro h;rw [eq_,h,mul_zero] at nz;exact nz rfl
  rw [eq_,padicValRat.mul (by positivity) un,padicValRat.pow (by norm_num:(2:ℚ)≠0),
    show padicValRat 2 (2:ℚ)=1 from padicValRat.self (p:=2) (by decide),mul_one] at size
  have h:=base_order u;omega

theorem unit_inverse {S:Type*} [CommRing S] (φ:Base→+*S) (u:Base) (hu:IsUnit u):
    φ (Ring.inverse u)=Ring.inverse (φ u):=by
  have eq:φ (Ring.inverse u)*φ u=1:=by rw [←map_mul,Ring.inverse_mul_cancel _ hu,map_one]
  exact ((Ring.eq_mul_inverse_iff_mul_eq _ (1:S) _ (hu.map φ)).mpr eq).trans (one_mul _)

theorem root_probe_map {S:Type*} [CommRing S] (φ:Base→+*S) (center t d:Word m):
    φ (probe Base center t d 1)=probe S center t d 1:=by
  simp only [probe,map_mul,unit_inverse φ _ (base_odd _ (denominator_odd_part center)),map_intCast,map_natCast,
    map_prod,map_add,map_one]

theorem root_mode_map {S:Type*} [CommRing S] (φ:Base→+*S) (center t d:Word (a+1))
    (h:Odd (gap t d)) (b:ℕ):
    φ (mode center t d 2 b (1:Base))=mode center t d 2 b (1:S):=by
  have co:=odd_gap_content h
  have db:deltaUnit t d (1:Base)=(distance t d:Base):=by simp [deltaUnit,distance,oddGap,slope,co]
  have ds:deltaUnit t d (1:S)=(distance t d:S):=by simp [deltaUnit,distance,oddGap,slope,co]
  obtain ⟨u,hu⟩:=h;have odd_:Odd (distance t d):=by refine ⟨u+2^a,?_⟩;rw [distance,hu,pow_succ];ring
  simp only [mode,map_mul,root_probe_map,map_pow,ratio,db,ds,unit_inverse φ _ (base_odd _ odd_),map_intCast,map_natCast]

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.original_word
#print axioms Paper7.NativeMersenne.root_mode_map
