import Paper7.FinitePrecisionNativeContent
import Paper7.FinitePrecisionNativeProbes
import Paper7.FinitePrecisionPromiseBase

/-! The normalized Cauchy polynomial used by the original packet deformation.
It evaluates at every extension-ring probe using only its odd denominator. -/

namespace Paper7.NativeCauchy

open FinitePrecision Polynomial TruncatedProbeMenu
open scoped Polynomial BigOperators

variable {m:ℕ} {R S:Type*} [CommRing R] [CommRing S]

noncomputable def factor (R:Type*) [CommRing R] (t q:Word m) : R[X] :=
  C (oddGap t q:R)+C (slope t q:R)*X

noncomputable def localKernel (R:Type*) [CommRing R] (center t d:Word m) : R[X] :=
  C (Ring.inverse (oddDen center:R))*C (slope t d:R)*∏q∈Finset.univ.erase d,factor R t q

theorem factor_cancel (t q:Word m) :
    C (content t q:R)*factor R t q=C (gap t q:R)+C ((2^m:ℕ):R)*X := by
  have h:=congrArg (fun n:ℤ=>(n:R)) (gap_split t q)
  have h':=congrArg (fun n:ℕ=>(n:R)) (period_split t q)
  push_cast at h h'
  simp only [factor,mul_add,←mul_assoc,←map_mul,show (content t q:R)*(oddGap t q:R)=(gap t q:R) from h,
    show (content t q:R)*(slope t q:R)=((2^m:ℕ):R) from by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h']

theorem cleared_kernel (center t d:Word m) (hd:IsUnit (oddDen center:R)) :
    C (denominator center:R)*localKernel R center t d=
      ∏q∈Finset.univ.erase d,(C (gap t q:R)+C ((2^m:ℕ):R)*X) := by
  rw [←show ∏q∈Finset.univ.erase d,C (content t q:R)*factor R t q=
        ∏q∈Finset.univ.erase d,(C (gap t q:R)+C ((2^m:ℕ):R)*X) from
      Finset.prod_congr rfl (fun q _=>factor_cancel t q)]
  rw [Finset.prod_mul_distrib,←map_prod]
  have eo : (omitted t d:R)=(slope t d:R)*(omitted center center:R) := by
    simpa only [Nat.cast_mul] using congrArg (fun n:ℕ=>(n:R)) (omitted_split t d center)
  have hn : (∏q∈Finset.univ.erase d,(content t q:R))=(omitted t d:R) := by simp [omitted]
  have hi:=congrArg (C:R→+*R[X]) (Ring.mul_inverse_cancel _ hd)
  simp only [map_mul,map_one] at hi
  rw [hn,eo,localKernel,denominator_split,Int.cast_mul,Int.cast_natCast,map_mul,map_mul]
  linear_combination (C (omitted center center:R)*C (slope t d:R)*
    (∏q∈Finset.univ.erase d,factor R t q))*hi

theorem local_degree (center t d:Word m) : (localKernel R center t d).natDegree≤2^m-1 := by
  unfold localKernel
  apply (natDegree_mul_le ..).trans
  rw [←map_mul,natDegree_C,zero_add]
  apply (natDegree_prod_le ..).trans
  calc
    _≤∑_q∈Finset.univ.erase d,1 := by
      apply Finset.sum_le_sum
      intro q _
      apply (natDegree_add_le ..).trans (max_le (by simp) _)
      exact (natDegree_mul_le ..).trans (by simpa only [natDegree_C,zero_add] using (natDegree_X_le (R:=R)))
    _=_ := by simp [Word]

theorem base_odd (z:ℤ) (h:Odd z) : IsUnit (z:Base) := by
  let u:oddDenominators:=⟨z,h.natAbs.coprime_two_right⟩
  simpa only [u,eq_intCast] using IsLocalization.map_units Base u

theorem map_local (φ:R→+*S) (center t d:Word m) (hd:IsUnit (oddDen center:R)) :
    (localKernel R center t d).map φ=localKernel S center t d := by
  have hi:φ (Ring.inverse (oddDen center:R))=Ring.inverse (oddDen center:S) := by
    have e: φ (Ring.inverse (oddDen center:R))*(oddDen center:S)=1 := by
      rw [←map_intCast φ,←map_mul,Ring.inverse_mul_cancel _ hd,map_one]
    exact (Ring.eq_mul_inverse_iff_mul_eq _ (1:S) _ (by simpa using hd.map φ)).mpr (by simpa using e) |>.trans (one_mul _)
  simp only [localKernel,Polynomial.map_mul,Polynomial.map_C,hi,map_natCast,Polynomial.map_prod,
    factor,Polynomial.map_add,map_intCast,Polynomial.map_X,Polynomial.map_natCast,Polynomial.map_intCast]

theorem localized_kernel (φ:Base→+*S) (center t d:Word m) :
    (localKernel Base center t d).map φ=localKernel S center t d :=
  map_local φ center t d (base_odd _ (denominator_odd_part center))

def node (center q:Word m) : ℤ := gap q center

noncomputable def original (center d:Word m) : ℚ[X] :=
  C ((denominator center:ℚ)⁻¹)*∏q∈Finset.univ.erase d,(X-C (node center q:ℚ))

theorem denominator_nonzero (center:Word m) : denominator center≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro q h hz
  apply (Finset.mem_erase.mp h).1
  apply ZMod.val_injective
  unfold gap at hz
  omega

theorem original_at_chart (center t d:Word m) :
    (original center d).comp (C (node center t:ℚ)+C ((2^m:ℕ):ℚ)*X)=localKernel ℚ center t d := by
  have hd : (denominator center:ℚ)≠0 := by exact_mod_cast denominator_nonzero center
  have ho : (oddDen center:ℚ)≠0 := by
    exact_mod_cast (show oddDen center≠0 by
      have h:=denominator_odd_part center;rintro he;rw [he] at h;simp at h)
  have e:=cleared_kernel (R:=ℚ) center t d (isUnit_iff_ne_zero.mpr ho)
  rw [original,mul_comp,C_comp,prod_comp]
  simp only [sub_comp,X_comp,C_comp]
  have hl(q:Word m) : C (node center t:ℚ)+C ((2^m:ℕ):ℚ)*X-C (node center q:ℚ)=
      C (gap t q:ℚ)+C ((2^m:ℕ):ℚ)*X := by
    have he:node center t-node center q=gap t q := by simp [node,gap]
    have hr:=congrArg (fun n:ℤ=>C (n:ℚ)) he
    simp only [Int.cast_sub,map_sub] at hr
    linear_combination hr
  simp_rw [hl]
  rw [←e,←mul_assoc,←map_mul,inv_mul_cancel₀ hd,map_one,one_mul]

noncomputable def probe (R:Type*) [CommRing R] (center t d:Word m) (z:R) : R :=
  Ring.inverse (oddDen center:R)*(slope t d:R)*
    ∏q∈Finset.univ.erase d,((oddGap t q:R)+(slope t q:R)*z)

theorem probe_eval (center t d:Word m) (z:R) :
    probe R center t d z=(localKernel R center t d).eval z := by
  simp [localKernel,factor,probe,eval_prod]

#print axioms cleared_kernel
#print axioms local_degree
#print axioms localized_kernel
#print axioms original_at_chart
#print axioms probe_eval

end Paper7.NativeCauchy
