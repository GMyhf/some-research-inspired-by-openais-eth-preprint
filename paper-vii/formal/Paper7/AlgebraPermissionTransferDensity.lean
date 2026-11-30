import Paper7.AlgebraPermissionTransferCoordinates
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Funext

/-! Full faithfulness on every rational homogeneous form, for the exact
(h+1)^3 nonadaptive finite grid of ordered integral matrix powers. -/
namespace Paper7.PermissionTransferDensity
open MvPolynomial PermissionTransferCoordinates PermissionTransferJacobian
  PermissionTransferLine PermissionTransferGrid
open scoped Classical BigOperators

theorem compose (v:Fin 4→ℚ) (p:R):
    eval v (aeval coords p)=eval (fun j=>eval v (coords j)) p:=by
  induction p using MvPolynomial.induction_on with
  | C r=>simp
  | add p q hp hq=>simp only [map_add,hp,hq]
  | mul_X p i hp=>simp only [map_mul,aeval_X,eval_X,hp]

theorem original (p:R) (hp:Hom p h)
    (zero:∀k l m:Fin (h+1),eval (flat (grid k.val l.val m.val)) p=0):p=0:=by
  apply faithful coords regular
  apply MvPolynomial.funext;intro v
  rw [map_zero,compose]
  simp_rw [eval_coords]
  rw [scale p hp,dense_panel p hp zero,mul_zero]

#print axioms original
end Paper7.PermissionTransferDensity
