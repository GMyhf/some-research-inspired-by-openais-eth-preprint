import Paper7.NativeDfsPublicRate
import Paper7.NativeDfsFileBounds
/-! Uniform natural-number and real envelopes at an actual active
site. Each prefix of its address cursor uses exactly the numerical
inputs installed in the physical frame. -/
noncomputable section
namespace Paper7.NativeDfsActive.Rate
open NativePrinted NativeMesh NativeBudget NativePhysicalSlots NativePhysicalSlots.Packing NativeDfsSchedule
open NativeDfsBudget.Masked.Runtime NativeDfsBudget.Masked NativeGraphLabels

def front (C c:ℕ):=c+64*C*(C+2)+1

theorem bounded_nominal {s δ j m p C c:ℕ} (large:Depth.threshold C≤(s/δ).log2)
    (on_:leafThreshold s (s/δ).log2<m) (path:8^j*m≤C*s) (old:p≤cap C c s (s/δ).log2 j)
    (t:Points (exponent (s/δ).log2 j) (levels (s/δ).log2 j)):
    p+extra m t≤front C c*(s+1)^4:=by
  let l:=(s/δ).log2
  obtain ⟨_,_,um,_,down⟩:=Depth.original s δ j m C large on_ path
  have ls:l≤s:=(Nat.log2_le_self _).trans (Nat.div_le_self ..)
  have pos:0<l:=by change (131072*C+4)^2≤l at large;nlinarith [Nat.zero_le (C*C)]
  have ratio:s/δ≠0:=by intro f;dsimp only [l] at pos;rw [f] at pos;contradiction
  have lb:2^l≤s:=(Nat.log2_self_le ratio).trans (Nat.div_le_self ..)
  have step:=next ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide:0<8))).trans path) old um t
  have prev:previous l (j+1)≤l:=by have h:=exponent_bound l (j+1);rw [grow] at h;omega
  have exp:2^(previous l (j+1))≤s+1:=(Nat.pow_le_pow_right (by decide) prev).trans (lb.trans (Nat.le_succ _))
  have js:j≤2^j:=Nat.lt_two_pow_self.le
  have dj:2^j≤(2^j)^3:=by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.two_pow_pos j) (by decide:1≤3)
  have djs:j<C*s:=(js.trans dj).trans_lt (down.trans_le (Nat.mul_le_mul_left _ ((Nat.sqrt_le_self l).trans ls)))
  have u:j+1≤(C+2)*(s+1):=by nlinarith only [djs]
  have cof:c+64*C*(j+1)+1≤front C c*(s+1):=by
    unfold front;nlinarith only [Nat.mul_le_mul_left (64*C) u,Nat.zero_le (c*s),Nat.zero_le s]
  have q:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (s+1) cof) (Nat.add_le_add_right ls 1)) exp
  calc _≤cap C c s l (j+1):=step
       _≤front C c*(s+1)*(s+1)*(s+1)*(s+1):=q
       _=_:=by ring

theorem exp_two (a:ℝ) (pos:0≤a):Real.exp a≤(2:ℝ)^(2*a):=by
  rw [Real.rpow_def_of_pos (by norm_num:0<(2:ℝ)),Real.exp_le_exp]
  have q:=Real.one_sub_inv_le_log_of_pos (by norm_num:0<(2:ℝ));norm_num at q
  nlinarith only [mul_le_mul_of_nonneg_right q pos]

def polynomial (C c s:ℕ):=(6*(C*s)*(front C c*(s+1)^4)+1)*(C*s+2)
def exponentFee (C c:ℕ):=1024*C*(pointFactor C c+12)

theorem cursor_bound (z:Parent) (C c:ℕ) (large:Depth.threshold C≤(z.site.scale/z.site.delta).log2)
    (path:8^z.site.depth*z.site.E≤C*z.site.scale)
    (old:z.p≤cap C c z.site.scale (z.site.scale/z.site.delta).log2 z.site.depth) (t:z.points):
    let s:=z.site;let l:=(s.scale/s.delta).log2;let f:=(NodePoint.mk z t).bank
    (f.end_:ℝ)≤polynomial C c s.scale*(2:ℝ)^((exponentFee C c:ℝ)*share s.scale l s.depth):=by
  let s:=z.site;let l:=(s.scale/s.delta).log2;let d:=Point.layer t;let u:=levels l s.depth
  have lg:0<l:=by have h:=s.large;omega
  obtain ⟨up,_,um,_,down⟩:=Depth.original s.scale s.delta s.depth s.E C large s.active path
  have volume:packets s.tag*2^s.a≤3*s.E:=(packed s.x s.y s.scale s.delta s.depth s.pos s.large s.active s.left s.right).2.1
  have bound:=cursor lg s.active down um up old t s.tag d rfl volume s.E
  have mass:s.E≤C*s.scale:=(Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide:0<8))).trans path
  have nc:packets s.tag*2^(d.val+1)≤6*(C*s.scale):=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos (s.a-d.val))).trans ((color_stride s.tag d volume).trans (Nat.mul_le_mul_left _ mass))
  have np:=bounded_nominal large s.active path old t
  have pref:((packets s.tag*2^(d.val+1))*(z.p+extra s.E t-1)+1)*(s.E+2)≤polynomial C c s.scale:=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul nc ((Nat.sub_le ..).trans np)) 1) (Nat.add_le_add_right mass 2)
  have geo:=active_piece lg up path
  let a:=((pointFactor C c:ℝ)+12)*s.E/Real.sqrt u
  have a0:0≤a:=by dsimp only [a];positivity
  have exponent_:2*a≤(exponentFee C c:ℝ)*share s.scale l s.depth:=by
    change 2*(((pointFactor C c:ℝ)+12)*s.E/Real.sqrt u)≤_
    rw [mul_div_assoc];unfold exponentFee;push_cast
    nlinarith only [mul_le_mul_of_nonneg_left geo (show 0≤((pointFactor C c:ℝ)+12)*2 by positivity)]
  apply bound.trans
  have pre:(((packets s.tag*2^(d.val+1))*(z.p+extra s.E t-1)+1)*(s.E+2):ℕ)≤polynomial C c s.scale:=pref
  apply mul_le_mul (by exact_mod_cast pre) ((exp_two a a0).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) exponent_))
  · exact (Real.exp_pos _).le
  · exact Nat.cast_nonneg _

end Paper7.NativeDfsActive.Rate
#print axioms Paper7.NativeDfsActive.Rate.cursor_bound
