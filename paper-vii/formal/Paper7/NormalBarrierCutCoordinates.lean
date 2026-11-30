import Paper7.NormalBarrierGraphCorrelation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Both private maps onto the r independent binary coordinates are
surjective. The column assertion extends an actual linear functional
from the image and evaluates it on the ordinary coordinate basis. -/

noncomputable section
namespace Paper7.NormalBarrier.Fourier
open scoped BigOperators
open QuadraticVerifier
variable {A B:Type*} [Fintype A] [Fintype B]

def rangeBasis (M:Cube A→ₗ[F]Cube B) : Module.Basis (Fin (rank M)) F (LinearMap.range M) :=
  Module.finBasis F (LinearMap.range M)

def rowCode (M:Cube A→ₗ[F]Cube B) (x:Cube A) : Cube (Fin (rank M)) :=
  (rangeBasis M).equivFun (M.rangeRestrict x)

def colCode (M:Cube A→ₗ[F]Cube B) (y:Cube B) : Cube (Fin (rank M)) := fun i => dot y ((rangeBasis M i).val)

theorem row_onto (M:Cube A→ₗ[F]Cube B) : Function.Surjective (rowCode M) :=
  (rangeBasis M).equivFun.surjective.comp (fun ⟨_,x,h⟩ => ⟨x,Subtype.ext h⟩)

def dotForm (y:Cube B) : Cube B→ₗ[F]F where
  toFun := dot y
  map_add' u v := by simp [dot,mul_add,Finset.sum_add_distrib]
  map_smul' t x := by simp [dot,Finset.mul_sum,mul_left_comm]

theorem functional_dot (q:Cube B→ₗ[F]F) (x:Cube B) :
    q x=dot (fun i => q (Pi.basisFun F B i)) x := by
  conv_lhs => rw [←(Pi.basisFun F B).sum_repr x,map_sum]
  simp only [map_smul,smul_eq_mul,Pi.basisFun_repr,dot,mul_comm]

theorem col_onto (M:Cube A→ₗ[F]Cube B) : Function.Surjective (colCode M) := by
  intro v
  let L := LinearMap.range M
  let f := (rangeBasis M).constr F v
  obtain ⟨q,restricted⟩ := LinearMap.dualMap_surjective_of_injective L.injective_subtype f
  refine ⟨fun j => q (Pi.basisFun F B j),?_⟩
  funext i
  change dot _ ((rangeBasis M i).val)=v i
  rw [←functional_dot]
  have h := congrArg (fun h:L→ₗ[F]F => h (rangeBasis M i)) restricted
  change q ((rangeBasis M i).val)=f (rangeBasis M i) at h
  exact h.trans ((rangeBasis M).constr_basis F v i)

theorem dot_coordinates (M:Cube A→ₗ[F]Cube B) (x:Cube A) (y:Cube B) :
    dot y (M x)=dot (rowCode M x) (colCode M y) := by
  let φ := (dotForm y).comp (LinearMap.range M).subtype
  have h := congrArg (fun v:LinearMap.range M => φ v) ((rangeBasis M).sum_repr (M.rangeRestrict x)).symm
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact h

end Paper7.NormalBarrier.Fourier

#print axioms Paper7.NormalBarrier.Fourier.dot_coordinates
#print axioms Paper7.NormalBarrier.Fourier.col_onto
