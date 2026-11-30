import Paper7.NativeDfsMaskedCount
import Paper7.NativeDfsNextGraph

/-! The rectangular traversal has exactly two dyadic half-blocks per
packet. Its full colour count, including disabled entries and all
padding packets, satisfies the original bound at every active node. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Masked
open NativePhysicalSlots NativePhysicalSlots.Packing NativeGraphTable NativeGraphLabels

theorem color_stride (tag:Fin E→Class a) (d:Fin a) (capacity:packets tag*2^a≤3*E):
    (packets tag*2^(d.val+1))*2^(a-d.val)≤6*E:=by
  calc
    _=2*(packets tag*2^a):=by
      have power:(2^d.val:ℕ)*2^(a-d.val)=2^a:=by rw [←pow_add,Nat.add_sub_of_le d.isLt.le]
      rw [pow_succ,←power];ring
    _≤6*E:=by omega

theorem charged (tag:Fin E→Class a) (d:Fin a) (n m:ℕ) (capacity:packets tag*2^a≤3*E) (b:ℝ) (hb:0<b):
    let c:=packets tag*2^(d.val+1);let D:ℕ:=2^(a-d.val)
    (traffic (weights (on (symbols (labels tag) d) d.val) n) n m:ℝ)≤
      ((c*n+1)*(m+2):ℕ)*Real.exp (b*n+(12*E)/(D*b)):=by
  let C:=packets tag*2^(d.val+1);let D:ℕ:=2^(a-d.val)
  have c_:C*D≤6*E:=color_stride tag d capacity
  have cr:(C:ℝ)*D≤6*E:=by exact_mod_cast c_
  have dp:0<(D:ℝ):=by exact_mod_cast Nat.two_pow_pos (a-d.val)
  apply (cost_bound (on (symbols (labels tag) d) d.val) n m b hb).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _);apply Real.exp_le_exp.mpr;apply add_le_add_left
  change 2*(C:ℝ)/b≤12*E/(D*b)
  rw [div_le_div_iff₀ hb (mul_pos dp hb)]
  nlinarith [mul_le_mul_of_nonneg_right cr hb.le]

end Paper7.NativeDfsBudget.Masked
#print axioms Paper7.NativeDfsBudget.Masked.charged
