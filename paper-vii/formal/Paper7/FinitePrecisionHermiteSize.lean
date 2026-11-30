import Paper7.FinitePrecisionHermiteEmitter

/-! Explicit polynomial sizes of the emitted integer expressions.
The multiplicities may vary independently at every input node. -/

namespace Paper7.HermiteEmitter

open Expr
variable {Q H:ℕ} (x:Fin Q→ℤ) (n:Fin Q→ℕ) (bounded:∀i,n i≤H) (i:Fin Q)

def baseSize (Q H:ℕ):=8*(Q+1)*(H+1)
def rowSize (Q H:ℕ):=128*(Q+1)*(H+1)^3

include bounded in
theorem nodal_size (Y:Expr) (small:Y.nodes≤3) :
    (nodalExpr x n i Y).nodes≤baseSize Q H := by
  rw [nodalExpr]
  apply (count_product _ _ (6*(H+1)) _).trans
  · unfold baseSize;nlinarith
  · intro h;by_cases eq:h=i
    · rw [if_pos eq,nodes];omega
    · rw [if_neg eq,power_size,nodes,nodes]
      have mul:=Nat.mul_le_mul (bounded h) (show Y.nodes+1+1+1≤6 by omega)
      nlinarith

include bounded in
theorem den_size : (denExpr x n i).nodes≤baseSize Q H := nodal_size x n bounded i _ (by change 1≤3;decide)

include bounded in
theorem error_size : (delta x n i).nodes≤2*baseSize Q H+1 := by
  have a:=nodal_size x n bounded i (Expr.add (.value (x i)) .symbol) (by change 3≤3;decide)
  have d:=den_size x n bounded i
  change (denExpr x n i).nodes+(nodalExpr x n i (.add (.value (x i)) .symbol)).nodes+1≤_
  omega

include bounded in
theorem range_size : (sumExpr x n i).nodes≤1+H*(3*H*(baseSize Q H+1)+4) := by
  have d:=den_size x n bounded i;have e:=error_size x n bounded i
  apply (count_total _ _ (3*H*(baseSize Q H+1)+3) ?_).trans
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (bounded i)) 1
  · intro q;rw [nodes,power_size,power_size]
    have hm:=Nat.mul_le_mul (show n i-q.val≤H from (Nat.sub_le ..).trans (bounded i)) (Nat.add_le_add_right d 1)
    have hn:=Nat.mul_le_mul (q.isLt.le.trans (bounded i)) (Nat.add_le_add_right e 1)
    nlinarith

include bounded in
theorem local_size (j:Fin (n i)) : (localExpr x n i j.val).nodes≤rowSize Q H := by
  have h:=range_size x n bounded i
  rw [localExpr,nodes,power_size,nodes]
  have t:=j.isLt.le.trans (bounded i)
  unfold rowSize baseSize at *;ring_nf at h ⊢;omega

include bounded in
theorem denominator_size : ((denExpr x n i).power (n i+1)).nodes≤rowSize Q H := by
  rw [power_size]
  have h:=Nat.mul_le_mul (Nat.add_le_add_right (bounded i) 1) (Nat.add_le_add_right (den_size x n bounded i) 1)
  unfold rowSize baseSize at *;ring_nf at h ⊢;omega

theorem base_le_row : baseSize Q H≤rowSize Q H := by unfold rowSize baseSize;ring_nf;omega

#print axioms local_size
#print axioms denominator_size

end Paper7.HermiteEmitter
