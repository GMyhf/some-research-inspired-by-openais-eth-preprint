import Paper7.FourCloneMomentKernel
import Paper7.FourCloneMomentAddress

/-! The genuine rational zero-probe shift is transported through the
odd-denominator base into the actual finite native coefficient ring.
A subdivision with at most one shifted incident port then contributes
exactly one unary on its old column bit. -/
noncomputable section
namespace Paper7.FourCloneMoment.Kernel
open NativeCauchy NativePackets FinitePrecision TruncatedProbeMenu NativeTiles ModeLabels SelectedRows
open scoped BigOperators
variable {a B:ℕ} (G:Layout a B) {R:Type} [CommRing R]

theorem map_zero_probe (φ:Base→+*R) {m:ℕ} (o t d:Word m):
    φ (probe Base o t d 0)=probe R o t d 0:=by
  simp only [probe_eval,←Polynomial.coeff_zero_eq_eval_zero,←localized_kernel φ,Polynomial.coeff_map]

theorem native_zero (φ:Base→+*R) (live:0<a) (p:Fin B) (i:Fin (G.rows p)) (j:Fin (G.cols p)):
    weights G (last a) (0:R) p i j=if (G.rowSlot p i).val=0 ∧ (G.colSlot p j).val=2^a-1 then (binomial a:R) else 0:=by
  let hot:Prop:=(G.rowSlot p i).val=0 ∧ (G.colSlot p j).val=2^a-1
  have original:weights G (last a) (0:Base) p i j=if hot then (binomial a:Base) else 0:=by
    apply rationalMap_injective
    rw [weights,map_zero_probe,apply_ite rationalMap,map_intCast,map_zero]
    exact rational_zero G live p i j
  have mapped:=congrArg φ original
  simpa only [weights,map_zero_probe,apply_ite φ,map_intCast,map_zero] using mapped

theorem binomial_sign (a:ℕ):binomial a<0:=by
  have pos:=Nat.two_pow_pos a
  have cap:2^a≤2^(a+1)-1:=by rw [pow_succ];omega
  exact neg_lt_zero.mpr (by exact_mod_cast Nat.choose_pos cap)
theorem binomial_size (a:ℕ):(binomial a).natAbs<2^(2*2^a):=by
  have pos:=Nat.two_pow_pos a
  have base:=(Nat.choose_le_two_pow (2^(a+1)-1) (2^a))
  simpa only [binomial,Int.natAbs_neg,Int.natAbs_natCast] using
    base.trans_lt (Nat.pow_lt_pow_right (by decide:1<2) (by rw [pow_succ];omega:2^(a+1)-1<2*2^a))

def literal (y:Bool) (x:R):R:=if y then x else 1-x
def subdivision (x y:R):R:=∑b:Bool,∑d:Bool,(if b=d then (1:R) else 0)*literal b x*literal d y
theorem sum_subdivision (x y:R):subdivision x y=(1-x)*(1-y)+x*y:=by simp [subdivision,literal,add_comm]
theorem matched_subdivision (x y:R) (exclusive:x=0 ∨ y=0):subdivision x y=1-x-y:=by
  rw [sum_subdivision];rcases exclusive with rfl|rfl <;> ring

end Paper7.FourCloneMoment.Kernel
#print axioms Paper7.FourCloneMoment.Kernel.native_zero
#print axioms Paper7.FourCloneMoment.Kernel.matched_subdivision
