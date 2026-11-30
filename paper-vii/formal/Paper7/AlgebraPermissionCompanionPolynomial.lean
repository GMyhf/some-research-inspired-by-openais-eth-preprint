import Paper7.AlgebraPermissionCompanion
import Mathlib.RingTheory.AdjoinRoot

/-! Any supplied monic polynomial of positive degree gives the actual
power basis and generator relation used by the table constructor. -/
namespace Paper7.PermissionCompanionPolynomial
open Polynomial
open scoped Polynomial BigOperators
variable {R:Type} [CommRing R] (f:R[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
def coeffs (i:Fin (n+1)):R:=f.coeff i

include hm deg in
theorem modulus:PermissionCompanion.modulus (coeffs f (n:=n))=f:=by
  dsimp only [PermissionCompanion.modulus,PermissionCompanion.poly,coeffs]
  conv_rhs=>rw [f.as_sum_range_C_mul_X_pow,deg,Finset.sum_range_succ]
  rw [show f.coeff (n+1)=1 from deg ▸ hm.coeff_natDegree,C_1,one_mul,Fin.sum_univ_eq_sum_range (fun i:ℕ=>C (f.coeff i)*X^i)];ring

noncomputable def basis:Module.Basis (Fin (n+1)) R (AdjoinRoot f):=(AdjoinRoot.powerBasis' hm).basis.reindex (finCongr deg)
theorem powers (i:Fin (n+1)):basis f hm deg i=(AdjoinRoot.root f)^i.val:=by
  rw [basis,Module.Basis.reindex_apply,(AdjoinRoot.powerBasis' hm).basis_eq_pow];rfl

include hm deg in
theorem relation:aeval (AdjoinRoot.root f) (PermissionCompanion.modulus (coeffs f (n:=n)))=0:=by
  rw [modulus f hm deg];exact AdjoinRoot.eval₂_root f

#print axioms modulus
#print axioms powers
#print axioms relation
end Paper7.PermissionCompanionPolynomial
