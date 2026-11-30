import Paper7.NativeHermiteOriginalRow
import Paper7.NativeDfsOriginScaling

/-! The common internal accumulator width bounds the actual printed,
possibly unreduced denominator. Each child keeps its own original
nominal precision; only the parent's workspace is enlarged. -/
namespace Paper7.NativeHermiteMachine.Mesh
open NativeMesh HermiteEmitter NativeBinary FinitePrecision

def maxOrder (M u:ℕ):ℕ:=height M u*u
def commonWidth (M a u:ℕ):ℕ:=
  outputWidth (2^(a+1)) (maxOrder M u) a*maxOrder M u+
    (a+1)*maxOrder M u+8*height M u*2^a+8*M*(a+1)

theorem order_bound (M:ℕ) (t:Points a u):count (height M u) t≤maxOrder M u:=
  Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem loss_bound (M:ℕ) (t:Points a u):NativeBudget.extra M t≤commonWidth M a u:=by
  have le_:NativeBudget.scale t≤2^a:=Nat.div_le_self _ _
  have mul_:=Nat.mul_le_mul_left (8*height M u) le_
  unfold NativeBudget.extra commonWidth
  omega

theorem denominator_bound (M:ℕ) (t:Points a u) (j:Fin (count (height M u) t)):
    ((pair (height M u) t j.val).2*2^((a+1)*j.val)).natAbs≤2^(commonWidth M a u):=by
  let H:=maxOrder M u
  let W:=outputWidth (2^(a+1)) H a*count (height M u) t
  have val:=(pair_bound (height M u) t j).2
  have nd:count (height M u) t≤H:=order_bound M t
  have w:W≤outputWidth (2^(a+1)) H a*H:=Nat.mul_le_mul_left _ nd
  have jj:(a+1)*j.val≤(a+1)*H:=Nat.mul_le_mul_left _ (j.isLt.le.trans nd)
  have room:W+(a+1)*j.val≤commonWidth M a u:=by
    unfold H at w jj
    unfold commonWidth
    omega
  have small:(pair (height M u) t j.val).2.natAbs≤2^W:=by change _≤2^W;change 2*(pair (height M u) t j.val).2.natAbs<2^W at val;omega
  rw [Int.natAbs_mul,Int.natAbs_pow]
  change (pair (height M u) t j.val).2.natAbs*2^((a+1)*j.val)≤_
  calc
    _≤2^W*2^((a+1)*j.val):=Nat.mul_le_mul_right _ small
    _=2^(W+(a+1)*j.val):=(pow_add ..).symm
    _≤2^(commonWidth M a u):=Nat.pow_le_pow_right (by decide) room

theorem numerator_bits (M:ℕ) (t:Points a u) (j:Fin (count (height M u) t)):
    let W:=outputWidth (2^(a+1)) (maxOrder M u) a*count (height M u) t
    0<W ∧ (pair (height M u) t j.val).1.natAbs<2^(W-1) ∧
      ((pair (height M u) t j.val).2*2^((a+1)*j.val)).natAbs<2^(W+(a+1)*j.val-1):=by
  let W:=outputWidth (2^(a+1)) (maxOrder M u) a*count (height M u) t
  obtain ⟨num,den⟩:=pair_bound (height M u) t j
  have pos:0<W:=Nat.mul_pos (by unfold outputWidth;omega) ((Nat.zero_le _).trans_lt j.isLt)
  have pow_:2^W=2*2^(W-1):=by rw [←pow_succ'];congr 1;omega
  change 2*(pair (height M u) t j.val).1.natAbs<2^W at num
  change 2*(pair (height M u) t j.val).2.natAbs<2^W at den
  rw [pow_] at num den
  have nn:=Nat.lt_of_mul_lt_mul_left num
  have dd:=Nat.lt_of_mul_lt_mul_left den
  refine ⟨pos,nn,?_⟩
  rw [Int.natAbs_mul,Int.natAbs_pow]
  change _*2^((a+1)*j.val)<_
  have bound:=Nat.mul_lt_mul_of_pos_right dd (Nat.two_pow_pos ((a+1)*j.val))
  rw [←pow_add] at bound
  exact (show W-1+(a+1)*j.val=W+(a+1)*j.val-1 from by omega) ▸ bound

end Paper7.NativeHermiteMachine.Mesh
#print axioms Paper7.NativeHermiteMachine.Mesh.denominator_bound
#print axioms Paper7.NativeHermiteMachine.Mesh.loss_bound
