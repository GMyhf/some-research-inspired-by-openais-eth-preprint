import Paper7.GlobalParityHankel
import Paper7.GlobalParityTowerStructure

/-! Multiplication by a tower entry gives an explicit binary block.
Its coefficient formula uses the physically enumerable tower product
table. The resulting square matrix is nonsingular exactly when the
original moment matrix over the extension is nonsingular. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerStructure
open Matrix Finset
open scoped BigOperators Matrix Classical
def flat (T:Stage m) (n:ℕ):(Fin n→T.K)≃((Fin n×Fin m)→F) where
  toFun x u:=T.coords (x u.1) u.2
  invFun f j:=T.coords.symm (fun r=>f (j,r))
  left_inv x:=by funext j;exact T.coords.symm_apply_apply (x j)
  right_inv y:=by funext p;exact congrFun (T.coords.apply_symm_apply (fun r=>y (p.1,r))) p.2
def block (T:Stage m) (A:Matrix (Fin n) (Fin n) T.K):Matrix (Fin n×Fin m) (Fin n×Fin m) F:=
  fun u v=>∑j,T.coords (A u.1 v.1) j*triple T v.2 j u.2
theorem action (T:Stage m) (A:Matrix (Fin n) (Fin n) T.K) (x:Fin n→T.K):
    (block T A).mulVec (flat T n x)=flat T n (A.mulVec x):=by
  funext p;rcases p with ⟨i,k⟩
  change (∑u:Fin n×Fin m,(∑j,T.coords (A i u.1) j*triple T u.2 j k)*T.coords (x u.1) u.2)=T.coords (∑v,A i v*x v) k
  rw [Fintype.sum_prod_type,map_sum,Finset.sum_apply];apply Finset.sum_congr rfl;intro j _
  rw [mul_comm (A i j),product_]
  apply Finset.sum_congr rfl;intro _ _;exact mul_comm .. 
theorem det_blocks (T:Stage m) (A:Matrix (Fin n) (Fin n) T.K):
    (block T A).det≠0 ↔ A.det≠0:=by
  rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_injective_iff_isUnit,
    ←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_injective_iff_isUnit]
  let f:=flat T n
  constructor
  · intro inject x y eq
    apply f.injective;apply inject;rw [action,action,eq]
  · intro inject x y eq
    obtain ⟨a,rfl⟩:=f.surjective x;obtain ⟨b,rfl⟩:=f.surjective y
    apply congrArg f;apply inject;apply f.injective
    exact (action T A a).symm.trans (eq.trans (action T A b))
#print axioms action
#print axioms det_blocks
end Paper7.GlobalParityMoment
end
