import Paper7.AlgebraOddLocal
import Paper7.AlgebraIntegralChart

/-! The complete origin row clears in the printed local precision
increment, including its actual truncated reciprocal and each retained
Taylor ordinate. -/

namespace Paper7.NativeBudget

open NativeCauchy NativePole NativeMesh NativeChart NativeIntegral TruncatedProbeMenu Polynomial
open scoped Polynomial BigOperators

variable {a u M : ℕ}

def scale (t:Points a u) := 2^a/2^(level (NativePackets.origin a) t.val)
def extra (M:ℕ) (t:Points a u) := 8*height M u*scale t+8*M*(a+1)
noncomputable def activeRow (M:ℕ) (t:Points a u) (j:Fin (count (height M u) t)) :=
  NativeHermite.weight value distinct (count (height M u)) t j/(period a)^j.val

theorem count_le (t:Points a u) (hu:u≤M) : count (height M u) t≤4*M := by
  have small := Nat.mul_le_mul_left (height M u) (Nat.sub_le u (level (NativePackets.origin a) t.val))
  have room := Nat.div_mul_le_self (3*M+u-1) u
  change (height M u)*(u-level (NativePackets.origin a) t.val)≤4*M
  apply small.trans
  unfold height
  omega

theorem row_budget (t:Points a u) (hu:u≤M) (j:Fin (count (height M u) t)) :
    (2:ℚ)^(extra M t)*activeRow M t j∈O := by
  let h:=height M u
  let n:=count h t
  let d:=scale t
  let b:=6*h*d
  let c:=(a+1)*n
  let v:=originMultiplier (NativePackets.origin a) t.val h u
  have good : (2:ℚ)^b*v∈O := clear (NativeLoss.source_lower t h)
  let z := -node (NativePackets.origin a) t.val
  let P := piece t h j.val
  have nn : 0<n := Nat.zero_lt_of_lt j.isLt
  have pc : (2:ℚ)^c*(P.map rationalMap).eval ((z:ℚ)/(2:ℚ)^(a+1))∈O :=
    scaled_eval (a+1) P (piece_degree t h j.val nn) z
  have back : (NativeBasis.backward value t (period a)).eval 0=(z:ℚ)/(2:ℚ)^(a+1) := by
    simp only [NativeBasis.backward,eval_mul,eval_C,eval_sub,eval_X,zero_sub,z,Int.cast_neg,value,period,div_eq_mul_inv,mul_comm]
  have row : activeRow M t j=v*(P.map rationalMap).eval ((z:ℚ)/(2:ℚ)^(a+1)) := by
    rw [activeRow,NativeBasis.origin_weight _ _ _ _ _ (period_ne a),NativeBasis.basis,eval_mul,mask_zero,eval_comp,back,←piece_map]
  have qbound := count_le t hu
  have csmall := Nat.mul_le_mul_left (a+1) qbound
  have budget : b+c≤extra M t := by
    dsimp [b,c,d,h,n,extra] at *
    nlinarith only [csmall]
  have power : (2:ℚ)^(extra M t)=2^(extra M t-(b+c))*(2^b*2^c) := by
    rw [←pow_add,←pow_add,Nat.sub_add_cancel budget]
  rw [row,power]
  have collect : ∀ x y:ℚ,x*y*(v*(P.map rationalMap).eval ((z:ℚ)/(2:ℚ)^(a+1)))=
      x*(y*v*(P.map rationalMap).eval ((z:ℚ)/(2:ℚ)^(a+1))) := by intro x y;ring
  rw [collect]
  apply O.mul_mem (O.pow_mem (show (2:ℚ)∈O from ⟨(2:Base),map_natCast rationalMap 2⟩) _)
  convert O.mul_mem good pc using 1; ring

#print axioms count_le
#print axioms row_budget

end Paper7.NativeBudget
