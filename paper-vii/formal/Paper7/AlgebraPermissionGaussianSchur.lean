import Paper7.AlgebraPermissionTransferHeight
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Eliminate a genuine nonzero first pivot and identify every
bordered subdeterminant of the reduced table with the determinant
before the step. The result applies to rectangularly selected minors. -/
namespace Paper7.PermissionGaussianSchur
open Matrix
open scoped Classical BigOperators Matrix
abbrev Square (n:ℕ):=Matrix (Fin n) (Fin n) ℚ

def block (n:ℕ):Unit⊕Fin n≃Fin (n+1) where
  toFun:=Sum.elim (fun _=>0) Fin.succ
  invFun:=Fin.cases (.inl ()) Sum.inr
  left_inv q:=by rcases q with ⟨⟩|i <;> rfl
  right_inv i:=by refine Fin.cases ?_ (fun j=>?_) i <;> rfl

def schur (A:Square (n+1)):Square n:=fun i j=>A i.succ j.succ-A i.succ 0*(A 0 0)⁻¹*A 0 j.succ

theorem det (A:Square (n+1)) (pivot:A 0 0≠0):A.det=A 0 0*(schur A).det:=by
  let H:Matrix Unit Unit ℚ:=fun _ _=>A 0 0
  let U:Matrix Unit (Fin n) ℚ:=fun _ j=>A 0 j.succ
  let L:Matrix (Fin n) Unit ℚ:=fun i _=>A i.succ 0
  let B:Square n:=fun i j=>A i.succ j.succ
  let J:Matrix Unit Unit ℚ:=fun _ _=>(A 0 0)⁻¹
  letI : Invertible H:=⟨J,by ext i j;cases i;cases j;simp [H,J,Matrix.mul_apply,pivot],
    by ext i j;cases i;cases j;simp [H,J,Matrix.mul_apply,pivot]⟩
  have eq:A.submatrix (block n) (block n)=Matrix.fromBlocks H U L B:=by
    ext i j;cases i <;> cases j <;> rfl
  have reduced:B-L*⅟H*U=schur A:=by
    ext i j;change A i.succ j.succ-((L*J)*U) i j=_
    simp [schur,U,L,J,Matrix.mul_apply]
  rw [←Matrix.det_submatrix_equiv_self (block n),eq,Matrix.det_fromBlocks₁₁,reduced,Matrix.det_unique]

def border (u:Fin t→Fin n):Fin (t+1)→Fin (n+1):=Fin.cases 0 (fun i=>(u i).succ)

theorem subdet (A:Square (n+1)) (pivot:A 0 0≠0) (u v:Fin t→Fin n):
    (A.submatrix (border u) (border v)).det=A 0 0*((schur A).submatrix u v).det:=by
  exact det (A.submatrix (border u) (border v)) pivot

#print axioms det
#print axioms subdet
end Paper7.PermissionGaussianSchur
