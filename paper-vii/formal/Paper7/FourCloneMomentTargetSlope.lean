import Paper7.FourCloneMomentProbeDerivative

/-! First coefficient of the native crossing mode. The parity and
strict positivity of its rational denominator are obtained from the
actual retained row slot and native group labels. -/
noncomputable section
namespace Paper7.FourCloneMoment.ProbeDerivative
open NativePackets FinitePrecision NativeCauchy Polynomial TrivSqZeroExt
open scoped Polynomial BigOperators DualNumber
abbrev D:=DualNumber ℚ
def scalar (a b:ℕ) (gap:ℤ):ℚ:=(Kernel.binomial a:ℚ)*(2^(a+1):ℕ)*2^b/(gap:ℚ)^(b+1)
theorem inverse_head (x:D) (ok:x.fst≠0):(Ring.inverse x).fst=x.fst⁻¹:=by
  have unit:IsUnit x:=TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr ok)
  have fact:=congrArg (fun z:D=>z.fst) (Ring.inverse_mul_cancel x unit)
  change (Ring.inverse x).fst*x.fst=1 at fact
  apply (eq_div_iff ok).2 fact |>.trans (one_div _)
theorem crossing (a:ℕ) (live:0<a) (d:Word (a+1)) (b:ℕ)
    (positive:0<gap (Kernel.last a) d) (unit:content (Kernel.last a) d=1):
    mode (origin a) (Kernel.last a) d (2/content (Kernel.last a) d) b (ε:D)=
      (inr (scalar a b (gap (Kernel.last a) d)):D):=by
  let t:=Kernel.last a;let o:=origin a;let g:ℚ:=gap t d
  have neq:t≠d:=by intro eq_;change 0<gap t d at positive;rw [eq_] at positive;simp [gap] at positive
  have nonzero:g≠0:=by dsimp [g];exact_mod_cast positive.ne'
  have zeroK: (probe D o t d ε).fst=0:=by
    rw [←rational_kernel];change (localKernel ℚ o t d).coeff 0=_
    rw [zero a live d,if_neg neq]
  have oneK:(probe D o t d ε).snd=(2^(a+1):ℕ)*(Kernel.binomial a:ℚ)/g:=by
    rw [←rational_kernel];change (localKernel ℚ o t d).coeff 1=_
    apply (eq_div_iff nonzero).mpr;rw [mul_comm];exact first a live d neq
  have odd:oddGap t d=gap t d:=by unfold oddGap;rw [unit];simp
  have unitHead:(deltaUnit t d (ε:D)).fst=g:=by simp [deltaUnit,odd,g]
  have ratio_:(ratio t d 2 (ε:D)).fst=2/g:=by
    rw [ratio,fst_mul,inverse_head _ (unitHead ▸ nonzero),unitHead]
    change (2:ℚ)*g⁻¹=2/g;rw [div_eq_mul_inv]
  rw [unit,Nat.div_one,mode]
  apply TrivSqZeroExt.ext
  · rw [fst_mul,zeroK,zero_mul,fst_inr]
  · rw [snd_mul,snd_inr];change (probe D o t d ε).fst*(ratio t d 2 (ε:D)^b).snd+(probe D o t d ε).snd*(ratio t d 2 (ε:D)^b).fst=_
    rw [zeroK,zero_mul,zero_add,oneK,fst_pow,ratio_,div_pow]
    change _=(Kernel.binomial a:ℚ)*(2^(a+1):ℕ)*2^b/g^(b+1)
    rw [pow_succ];field_simp;ring
theorem negative (a b:ℕ) (g:ℤ) (positive:0<g):scalar a b g<0:=by
  unfold scalar;apply div_neg_of_neg_of_pos
  · apply mul_neg_of_neg_of_pos _ (by positivity);apply mul_neg_of_neg_of_pos _ (by positivity)
    exact_mod_cast Kernel.binomial_sign a
  · positivity
end Paper7.FourCloneMoment.ProbeDerivative
#print axioms Paper7.FourCloneMoment.ProbeDerivative.crossing
#print axioms Paper7.FourCloneMoment.ProbeDerivative.negative
