import Paper7.AlgebraPermissionTransferDerivative
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! A full-rank Jacobian makes the matrix-entry substitution faithful.
The argument takes formal partial derivatives in the original rational
polynomial rings. -/
namespace Paper7.PermissionTransferJacobian
open Finset MvPolynomial PermissionTransferDerivative
open scoped BigOperators Classical
variable {I:Type} [Fintype I] [DecidableEq I]

theorem chain (f:I→P I) (i:I) (p:P I):
    pderiv i (aeval f p)=∑j,aeval f (pderiv j p)*pderiv i (f j):=by
  classical
  induction p using MvPolynomial.induction_on with
  | C r=>simp
  | add p q hp hq=>simp [hp,hq,add_mul,sum_add_distrib]
  | mul_X p t ih=>
    simp only [map_mul,aeval_X,pderiv_mul,map_add]
    rw [ih,sum_mul]
    simp_rw [add_mul,sum_add_distrib]
    congr 1
    · apply sum_congr rfl;intro j _;ring
    · have e (j:I):aeval f (pderiv j (X t:P I))=if t=j then 1 else 0:=by by_cases h:t=j <;> simp [h]
      simp_rw [e,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,sum_ite_eq,mem_univ,if_true]

noncomputable def jac (f:I→P I):Matrix I I (P I):=fun i j=>pderiv i (f j)

theorem faithful (f:I→P I) (regular:(jac f).det≠0) (p:P I) (zero:aeval f p=0):p=0:=by
  classical
  suffices go:∀k:ℕ,∀q:P I,q.totalDegree≤k→aeval f q=0→q=0 from go _ p le_rfl zero
  intro k;induction k with
  | zero=>
    intro q hk hz
    have eq:=totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hk)
    rw [eq] at hz;exact eq.trans (by simpa only [aeval_C,algebraMap_eq] using hz)
  | succ k ih=>
    intro q hk hz
    have vanish:(jac f).mulVec (fun j=>aeval f (pderiv j q))=0:=by
      funext i;change (∑j,pderiv i (f j)*aeval f (pderiv j q))=0
      simpa only [mul_comm,hz,map_zero] using (chain f i q).symm
    have each:=Matrix.eq_zero_of_mulVec_eq_zero regular vanish
    have all_ (j:I):pderiv j q=0:=ih _ (lower j q k hk) (congrFun each j)
    have eq:=constant q all_
    rw [eq] at hz
    exact eq.trans (by simpa only [aeval_C,algebraMap_eq] using hz)

#print axioms chain
#print axioms faithful
end Paper7.PermissionTransferJacobian
