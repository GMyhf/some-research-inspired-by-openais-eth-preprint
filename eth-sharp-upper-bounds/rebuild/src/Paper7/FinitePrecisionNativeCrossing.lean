import Paper7.FinitePrecisionNativeKernel
import Paper7.FinitePrecisionPromisePID
import Mathlib.RingTheory.Nilpotent.Basic

/-! The common numerator identity survives at each finite extension probe
after the *actual* local denominator content has been canceled. -/

namespace Paper7.NativeCauchy

open FinitePrecision Polynomial TruncatedProbeMenu
open scoped Polynomial BigOperators

variable {m:ℕ} {R:Type*} [CommRing R]

theorem cross_raw (center t d e:Word m) :
    (C (gap t d:ℚ)+C ((2^m:ℕ):ℚ)*X)*localKernel ℚ center t d=
      (C (gap t e:ℚ)+C ((2^m:ℕ):ℚ)*X)*localKernel ℚ center t e := by
  let w:=fun q:Word m=>C (gap t q:ℚ)+C ((2^m:ℕ):ℚ)*X
  have hd : (denominator center:ℚ)≠0 := by exact_mod_cast denominator_nonzero center
  have ho : (oddDen center:ℚ)≠0 := by
    exact_mod_cast (show oddDen center≠0 by have h:=denominator_odd_part center;rintro he;rw [he] at h;simp at h)
  apply mul_left_cancel₀ (C_ne_zero.mpr hd)
  change C _*(w d*_) = C _*(w e*_)
  rw [mul_left_comm (C _) (w d),mul_left_comm (C _) (w e),cleared_kernel center t d
    (isUnit_iff_ne_zero.mpr ho),cleared_kernel center t e (isUnit_iff_ne_zero.mpr ho)]
  exact (Finset.mul_prod_erase Finset.univ w (Finset.mem_univ d)).trans
    (Finset.mul_prod_erase Finset.univ w (Finset.mem_univ e)).symm

private theorem rationalUnits (z:oddDenominators) : IsUnit (Int.castRingHom ℚ z) := by
  apply isUnit_iff_ne_zero.mpr
  change ((z:ℤ):ℚ)≠0
  exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp (PromisePrecision.odd_regular z.property))

noncomputable def rationalMap : Base→+*ℚ :=
  IsLocalization.lift (g:=Int.castRingHom ℚ) rationalUnits

theorem rationalMap_injective : Function.Injective rationalMap := by
  apply (IsLocalization.lift_injective_iff rationalUnits).mpr
  intro x y
  exact (IsLocalization.injective Base PromisePrecision.odd_regular).eq_iff.trans (Int.cast_inj (α:=ℚ)).symm

theorem normalized_cross (center t d e:Word m) (step j:ℕ)
    (hgap:gap t e=gap t d-(content t d:ℤ)*step*j) :
    factor Base t d*localKernel Base center t d=
      (factor Base t d-C ((step*j:ℕ):Base))*localKernel Base center t e := by
  apply Polynomial.map_injective rationalMap rationalMap_injective
  have fmap : (factor Base t d).map rationalMap=factor ℚ t d := by
    simp [factor,Polynomial.map_add,Polynomial.map_mul]
  have hcmap : (C ((step*j:ℕ):Base)).map rationalMap=C ((step*j:ℕ):ℚ) := by
    rw [Polynomial.map_C,map_natCast]
  simp only [Polynomial.map_mul,localized_kernel,Polynomial.map_sub,hcmap,fmap]
  have hn : (content t d:ℚ)≠0 := by exact_mod_cast (content_pos t d).ne'
  apply mul_left_cancel₀ (C_ne_zero.mpr hn)
  rw [←mul_assoc,←mul_assoc,factor_cancel,mul_sub,factor_cancel,←map_mul]
  have he : C (gap t d:ℚ)+C ((2^m:ℕ):ℚ)*X-C ((content t d:ℚ)*(step*j:ℕ))=
      C (gap t e:ℚ)+C ((2^m:ℕ):ℚ)*X := by
    have hh:=congrArg (fun z:ℤ=>C (z:ℚ)) hgap
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,map_sub,map_mul] at hh
    simp only [Nat.cast_mul,map_mul]
    linear_combination -hh
  rw [he,cross_raw]

theorem probe_cross (φ:Base→+*R) (center t d e:Word m) (step j:ℕ)
    (hgap:gap t e=gap t d-(content t d:ℤ)*step*j) (z:R) :
    ((oddGap t d:R)+(slope t d:R)*z)*probe R center t d z=
      ((oddGap t d:R)+(slope t d:R)*z-(step*j:ℕ))*probe R center t e z := by
  have hh:=congrArg (fun P:Base[X]=>(P.map φ).eval z) (normalized_cross center t d e step j hgap)
  have ei (n:ℤ) : ((C (n:Base)).map φ).eval z=(n:R) := by rw [Polynomial.map_C,map_intCast,eval_C]
  have en (n:ℕ) : ((C (n:Base)).map φ).eval z=(n:R) := by rw [Polynomial.map_C,map_natCast,eval_C]
  simpa only [Polynomial.map_mul,Polynomial.map_sub,localized_kernel,factor,Polynomial.map_add,
    Polynomial.map_X,eval_add,eval_mul,eval_X,eval_sub,ei,en,←probe_eval] using hh

#print axioms cross_raw
#print axioms rationalMap_injective
#print axioms normalized_cross
#print axioms probe_cross

end Paper7.NativeCauchy
