import Paper7.GlobalParityMomentBlock
import Paper7.GlobalParityCoordinates
import Paper7.AlgebraPermissionGaussianDetCall

/-! The original Hankel support size is the largest nonsingular leading
order. The determinant test consumes an integer matrix with entries
zero or one. Its low bit detects nonsingularity of the original
extension-field principal block, including the empty determinant. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityHankel
open Matrix Finset
open scoped Matrix Classical BigOperators
def zeroOne (A:F):ℤ:=if A=1 then 1 else 0
def lifted (T:Stage m) (A:Matrix (Fin n) (Fin n) T.K):PermissionGaussianMinors.ZSquare (n*m):=
  fun i j=>zeroOne (block T A (finProdFinEquiv.symm i) (finProdFinEquiv.symm j))
theorem height (T:Stage m) (A:Matrix (Fin n) (Fin n) T.K):PermissionGaussianMinors.Height (lifted T A) 0:=by
  intro i j;unfold lifted zeroOne;split <;>norm_num
theorem cast_lift (v:F):((zeroOne v:ℤ):F)=v:=by
  rcases GlobalParityCoordinates.bit v with h|h <;>rw [h] <;>decide
theorem low_det (T:Stage m) (A:Matrix (Fin n) (Fin n) T.K):
    (((lifted T A).det:ℤ):F)≠0 ↔ A.det≠0:=by
  let φ:=Int.castRingHom F
  have mat:φ.mapMatrix (lifted T A)=(block T A).submatrix finProdFinEquiv.symm finProdFinEquiv.symm:=by
    ext i j;exact cast_lift _
  change φ (lifted T A).det≠0 ↔ _
  rw [φ.map_det,mat,Matrix.det_submatrix_equiv_self,det_blocks]
theorem decisive {K:Type*} [Field K] {W:Type*} [Fintype W] (a:W→K) (inject:Function.Injective a):
    (hankel a (Fintype.card W)).det≠0:=by
  let c:=Fintype.card W;let e:Fin c≃W:=(Fintype.equivFin W).symm
  let V:=Matrix.vandermonde (a∘e)
  have van:V.det≠0:=Matrix.det_vandermonde_ne_zero_iff.mpr (inject.comp e.injective)
  have same:hankel a c=Vᵀ*V:=by
    ext i j;rw [Matrix.mul_apply]
    change (∑x:W,a x^(i.val+j.val))=∑x:Fin c,a (e x)^i.val*a (e x)^j.val
    rw [←e.sum_comp (fun x=>a x^(i.val+j.val))];simp only [pow_add]
  rw [same,Matrix.det_mul,Matrix.det_transpose];exact mul_ne_zero van van

theorem largest {K:Type*} [Field K] {W:Type*} [Fintype W] (a:W→K) (inject:Function.Injective a)
    (d:ℕ) (regular:(hankel a d).det≠0):d≤Fintype.card W:=by
  by_contra! lt
  have size_:=GlobalParityHankel.recovery a inject d lt.le
  have rank:=Matrix.rank_of_isUnit (hankel a d) ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr regular))
  rw [Fintype.card_fin] at rank;omega
#print axioms low_det
#print axioms decisive
#print axioms largest
end Paper7.GlobalParityMoment
end
