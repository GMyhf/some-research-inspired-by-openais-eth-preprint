import Paper7.FinitePrecisionNativeCrossing
import Mathlib.Algebra.Ring.GeomSum

/-! Source tile coefficients and the exact finite geometric truncation at a
crossing. Its budget is derived from the actual numerical denominator. -/

namespace Paper7.NativeCauchy

open FinitePrecision TruncatedProbeMenu
open scoped BigOperators

variable {m:ℕ} {R:Type*} [CommRing R]

theorem stride_normalization (t d:Word m) (i:ℕ) (cross:¬((2:ℤ)^(i+1)∣gap t d)) :
    ∃s,2∣s ∧ content t d*s=2^(i+1) ∧ t≠d := by
  obtain ⟨v,_,hv⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (content_dvd_period t d)
  have h : v < i+1 := by
    by_contra! hn
    apply cross
    have h':(2:ℤ)^(i+1)∣(content t d:ℤ) := by rw [hv,Nat.cast_pow,Nat.cast_ofNat];exact pow_dvd_pow 2 hn
    exact h'.trans (content_dvd_gap t d)
  refine ⟨2^(i+1-v),dvd_pow_self _ (by omega),?_,?_⟩
  · rw [hv,←pow_add,Nat.add_sub_of_le h.le]
  · rintro rfl;apply cross;simp [gap]

def deltaUnit (t d:Word m) (z:R) := (oddGap t d:R)+(slope t d:R)*z

noncomputable def ratio (t d:Word m) (step:ℕ) (z:R) := (step:R)*Ring.inverse (deltaUnit t d z)

noncomputable def mode (center t d:Word m) (step k:ℕ) (z:R) :=
  probe R center t d z*ratio t d step z^k

theorem delta_unit (φ:Base→+*R) (t d:Word m) (hne:t≠d) {p:ℕ} (hp:(2:R)^p=0) (z:R) :
    IsUnit (deltaUnit t d z) := by
  have ho:IsUnit (oddGap t d:R) := by
    have e:=(base_odd _ (oddGap_odd hne)).map φ
    simpa only [map_intCast] using e
  obtain ⟨v,hv⟩:=slope_even hne
  have hn:IsNilpotent ((slope t d:R)*z) := by
    refine ⟨p,?_⟩
    rw [hv,Nat.cast_mul,Nat.cast_ofNat,mul_pow,mul_pow,hp,zero_mul,zero_mul]
  exact hn.isUnit_add_left_of_commute ho (Commute.all _ _)

theorem probe_even (center t d:Word m) (h:t≠d) (z:R) : (2:R)∣probe R center t d z := by
  obtain ⟨v,hv⟩:=slope_even h
  rw [probe,hv,Nat.cast_mul,Nat.cast_ofNat]
  exact (dvd_mul_of_dvd_right (dvd_mul_right _ _) _).mul_right _

theorem ratio_even (t d:Word m) (step:ℕ) (h:2∣step) (z:R) : (2:R)∣ratio t d step z := by
  obtain ⟨u,hu⟩:=h
  rw [ratio,hu,Nat.cast_mul,Nat.cast_ofNat]
  exact (dvd_mul_right _ _).mul_right _

theorem mode_weight (center t d:Word m) (step k:ℕ) (hc:t≠d) (h:2∣step) (z:R) :
    (2:R)^(k+1)∣mode center t d step k z := by
  obtain ⟨v,hv⟩:=probe_even center t d hc z
  obtain ⟨u,hu⟩:=ratio_even t d step h z
  refine ⟨v*u^k,?_⟩
  rw [mode,hv,hu,mul_pow,pow_succ];ring

theorem tile_expansion (φ:Base→+*R) (n:ℕ) (hp:(2:R)^(n+1)=0) (center t d e:Word m)
    (step j:ℕ) (hc:t≠d) (hs:2∣step) (hgap:gap t e=gap t d-(content t d:ℤ)*step*j) (z:R) :
    probe R center t e z=∑k∈Finset.range n,mode center t d step k z*(j:R)^k := by
  let u:=deltaUnit t d z
  let r:=ratio t d step z
  let f:=probe R center t d z
  let g:=probe R center t e z
  have hu:IsUnit u:=delta_unit φ t d hc hp z
  have hi:u*Ring.inverse u=1:=Ring.mul_inverse_cancel _ hu
  have e:u*f=(u-(step*j:ℕ))*g:=probe_cross φ center t d e step j hgap z
  have eq:(1-r*(j:R))*g=f := by
    apply hu.mul_left_cancel
    change u*((1-((step:R)*Ring.inverse u)*(j:R))*g)=u*f
    rw [e,Nat.cast_mul]
    linear_combination -((step:R)*(j:R)*g)*hi
  obtain ⟨v,hv⟩:=ratio_even t d step hs z
  change r=2*v at hv
  obtain ⟨w,hw⟩:=probe_even center t d hc z
  change f=2*w at hw
  have hn : (r*(j:R))^(n+1)=0 := by rw [hv,mul_pow,mul_pow,hp,zero_mul,zero_mul]
  have hz:f*(r*(j:R))^n=0 := by
    calc
      _=(2:R)^(n+1)*(w*(v*(j:R))^n) := by rw [hw,hv,mul_pow,mul_pow,mul_pow,pow_succ];ring
      _=0 := by rw [hp,zero_mul]
  have hunit:IsUnit (1-r*(j:R)):=IsNilpotent.isUnit_one_sub ⟨n+1,hn⟩
  change g=∑k∈Finset.range n,f*r^k*(j:R)^k
  simp only [mul_assoc,←mul_pow,←Finset.mul_sum]
  apply hunit.mul_left_cancel
  rw [eq]
  linear_combination f*(mul_geom_sum (r*(j:R)) n)+hz

#print axioms stride_normalization
#print axioms delta_unit
#print axioms mode_weight
#print axioms tile_expansion

end Paper7.NativeCauchy
