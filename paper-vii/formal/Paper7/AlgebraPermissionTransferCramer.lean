import Paper7.AlgebraPermissionTransferResponse
import Paper7.AlgebraPermissionTransferHeight
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! An explicit public rational solution uses only integer determinants
of the sampling matrix and its normal equations. No observed values
enter its denominator, any numerator, or the choice of sample. -/
namespace Paper7.PermissionTransferCramer
open Finset PermissionTransferRank PermissionTransferGrid PermissionTransferResponse
open scoped BigOperators Classical Matrix
attribute [local instance] Classical.propDecidable

noncomputable def A (h:ℕ):Matrix (Sample h) (Col h) ℤ:=fun s m=>PermissionTransferHeight.monomial (integer s) m
noncomputable def v (h:ℕ):Col h→ℤ:=PermissionTransferHeight.monomial 1
noncomputable def gram (h:ℕ):Matrix (Col h) (Col h) ℤ:=(A h)ᵀ*A h
noncomputable def den (h:ℕ):ℤ:=(gram h).det
noncomputable def num (h:ℕ):Sample h→ℤ:=(A h).mulVec ((gram h).cramer (v h))
noncomputable def theta (h:ℕ) (s:Sample h):ℚ:=(num h s:ℚ)/den h

theorem maps (B:PermissionClausePath.M) (m:Col h):
    (PermissionTransferHeight.monomial B m:ℚ)=row ((Int.castRingHom ℚ).mapMatrix B) m:=by
  simp only [PermissionTransferHeight.monomial,Int.cast_prod,Int.cast_pow,row];rfl

theorem actual (s:Sample h) (m:Col h):((A h s m:ℤ):ℚ)=row (point s) m:=by
  rw [A,maps,actual_grid]

theorem identity (m:Col h):((v h m:ℤ):ℚ)=row 1 m:=by
  rw [v,maps,map_one]

theorem nonzero (h:ℕ):den h≠0:=by
  let φ:=Int.castRingHom ℚ
  let B:Matrix (Sample h) (Col h) ℚ:=fun s m=>row (point s) m
  have inject_:Function.Injective B.mulVec:=Matrix.mulVec_injective_iff.mpr (columns h)
  have k:LinearMap.ker (Bᵀ*B).mulVecLin=⊥:=(Matrix.ker_mulVecLin_transpose_mul_self B).trans
    (LinearMap.ker_eq_bot.mpr inject_)
  have unit:IsUnit (Bᵀ*B):=Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp k)
  have nz:((Bᵀ*B).det)≠0:=((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  have eq:φ.mapMatrix (gram h)=Bᵀ*B:=by
    ext i j;change φ (∑s:Sample h,A h s i*A h s j)=∑s:Sample h,B s i*B s j
    simp only [map_sum,map_mul,B,φ,Int.coe_castRingHom,actual]
  intro hz;apply nz;rw [←eq,←φ.map_det,show (gram h).det=0 from hz,map_zero]

theorem integer_equations (h:ℕ):(A h)ᵀ.mulVec (num h)=(den h) • v h:=by
  rw [num,Matrix.mulVec_mulVec];exact Matrix.mulVec_cramer (gram h) (v h)

theorem decoded (h:ℕ) (m:Col h):∑s:Sample h,theta h s*row (point s) m=row 1 m:=by
  simp_rw [theta,div_mul_eq_mul_div,←actual];rw [←sum_div]
  apply (div_eq_iff (by exact_mod_cast nonzero h)).mpr
  rw [←identity]
  have eq:=congrFun (integer_equations h) m
  change (∑s:Sample h,A h s m*num h s)=den h*v h m at eq
  exact_mod_cast (by simpa only [mul_comm] using eq: (∑s:Sample h,num h s*A h s m)=v h m*den h)

#print axioms nonzero
#print axioms integer_equations
#print axioms decoded
end Paper7.PermissionTransferCramer
