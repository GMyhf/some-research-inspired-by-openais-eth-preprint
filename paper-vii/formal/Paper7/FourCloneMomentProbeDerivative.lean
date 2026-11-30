import Paper7.FourCloneMomentPartialShift
import Paper7.FinitePrecisionNativeCrossing
import Paper7.AlgebraPermissionUniversalRight
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Coeff

/-! A first-order calculation at the original last mesh node. The
scalar multiplying the genuine target port carries its actual
positive odd gap and the signed binomial of the original kernel. -/
noncomputable section
namespace Paper7.FourCloneMoment.ProbeDerivative
open NativePackets FinitePrecision NativeCauchy TruncatedProbeMenu Polynomial TrivSqZeroExt
open scoped Polynomial BigOperators DualNumber
variable {R:Type} [CommRing R]
def jet:R[X]→+*DualNumber R where
  toFun P:=⟨P.coeff 0,P.coeff 1⟩
  map_zero':=by apply TrivSqZeroExt.ext <;>simp
  map_one':=by apply TrivSqZeroExt.ext <;>simp [Polynomial.coeff_one]
  map_add' P Q:=by apply TrivSqZeroExt.ext <;>simp
  map_mul' P Q:=by
    apply TrivSqZeroExt.ext
    · exact mul_coeff_zero P Q
    · exact mul_coeff_one P Q
theorem jet_C (a:R):jet (C a)=(inl a:DualNumber R):=by apply TrivSqZeroExt.ext <;>simp [jet]
theorem jet_X:jet (X:R[X])=(ε:DualNumber R):=by apply TrivSqZeroExt.ext <;>simp [jet]
theorem jet_eval (P:R[X]):jet P=(P.map (inlHom R R)).eval ε:=by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq=>simp [hp,hq]
  | monomial n c=>rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,jet_C,jet_X];simp [Polynomial.map_mul]
theorem rational_kernel {m:ℕ} (o t d:Word m):
    jet (localKernel ℚ o t d)=probe (DualNumber ℚ) o t d ε:=by
  have unit:IsUnit (oddDen o:ℚ):=by
    apply isUnit_iff_ne_zero.mpr;exact_mod_cast (show oddDen o≠0 by have h:=denominator_odd_part o;rintro z;rw [z] at h;simp at h)
  rw [jet_eval,map_local (inlHom ℚ ℚ) o t d unit,probe_eval]
theorem zero (a:ℕ) (live:0<a) (d:Word (a+1)):
    (localKernel ℚ (origin a) (Kernel.last a) d).coeff 0=if Kernel.last a=d then (Kernel.binomial a:ℚ) else 0:=by
  rw [coeff_zero_eq_eval_zero,←probe_eval,Kernel.at_grid]
  by_cases eq_:Kernel.last a=d
  · rw [if_pos eq_,if_pos eq_,Kernel.denominator_ratio live,Int.cast_mul]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast denominator_nonzero (origin a))
  · rw [if_neg eq_,if_neg eq_]
theorem first (a:ℕ) (live:0<a) (d:Word (a+1)) (diff:Kernel.last a≠d):
    (gap (Kernel.last a) d:ℚ)*(localKernel ℚ (origin a) (Kernel.last a) d).coeff 1=
      (2^(a+1):ℕ)*(Kernel.binomial a:ℚ):=by
  let t:=Kernel.last a;let o:=origin a
  have rel:=congrArg (fun P:ℚ[X]=>P.coeff 1) (cross_raw o t d t)
  simp only [mul_coeff_one,coeff_add,coeff_C,coeff_C_mul,coeff_X_zero,coeff_X_one,mul_zero,add_zero,
    if_true,if_neg (by decide:1≠0),zero_add,mul_one] at rel
  have ld:=zero a live d;rw [if_neg diff] at ld
  have rt:=zero a live t;rw [if_pos rfl] at rt
  have gg:gap t t=0:=by simp [gap]
  change (gap t d:ℚ)*(localKernel ℚ o t d).coeff 1=_
  rw [gg,Int.cast_zero,zero_mul,zero_add,ld,mul_zero,add_zero,rt] at rel
  exact rel
theorem gap_sign {a B r:ℕ} {P:NativePackets.Layout a B} (L:NativeTiles.TileMap P 0 r) (s:ModeLabels.Symbols B r)
    (room:1<a) (pr:ModeLabels.Printed L s) (k:Fin B) (g:Fin r) (i:Fin (L.rows k g)) (u:ModeLabels.Tile 0)
    (cut:ModeLabels.src s k u≠g):
    let t:=Kernel.last a;let d:=FiniteTiles.anchor L (by omega:0<a) k g i u
    0<gap t d ∧ Odd (gap t d) ∧ content t d=1:=by
  let t:=Kernel.last a;let d:=FiniteTiles.anchor L (by omega:0<a) k g i u
  have live:0<a:=by omega
  have ca:=FiniteTiles.anchor_gap L live k g i u
  have base:node (origin a) t=((2^a:ℕ):ℤ)-1:=PermissionUniversalRight.node_right
  have raw:gap t d=((2^a:ℕ):ℤ)-1-u.val+(P.rowSlot k (L.rowAt k ⟨g,i⟩)).val:=by
    change node (origin a) d=_ at ca;unfold node gap at ca base;unfold gap;omega
  have up:=u.isLt;change u.val<2 at up
  have L_:4≤2^a:=Nat.pow_le_pow_right (by decide:0<2) room
  have pos:0<gap t d:=by rw [raw];omega
  have cross:=ModeLabels.address_cross L s pr live t (PermissionUniversalRight.active live) k g i u cut
  have odd:Odd (gap t d):=by
    apply Int.not_even_iff_odd.mp;intro h;apply cross;simpa using even_iff_two_dvd.mp h
  have content_:content t d=1:=by
    rw [content_gcd,Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast];exact odd.natAbs.coprime_two_right.pow_right _
  exact ⟨pos,odd,content_⟩
end Paper7.FourCloneMoment.ProbeDerivative
#print axioms Paper7.FourCloneMoment.ProbeDerivative.first
#print axioms Paper7.FourCloneMoment.ProbeDerivative.gap_sign
