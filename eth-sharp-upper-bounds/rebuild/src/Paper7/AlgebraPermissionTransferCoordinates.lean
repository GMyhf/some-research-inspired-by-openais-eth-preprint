import Paper7.AlgebraPermissionTransferGrid
import Paper7.AlgebraPermissionTransferJacobian

/-! Four matrix-entry polynomials of the scaled three-parameter map.
Their differential at the origin is computed from the actual integer
negative-one edge and the three transfer matrices. -/
namespace Paper7.PermissionTransferCoordinates
open Finset MvPolynomial PermissionTransferAxis PermissionTransferGrid PermissionTransferJacobian
open scoped BigOperators Classical
abbrev R:=MvPolynomial (Fin 4) ℚ

noncomputable def coords (j:Fin 4):R:=(1+X 0)*(
  C (flat E j)+X 1*C (flat (E*gen 0) j)+X 2*C (flat (E*gen 1) j)+X 3*C (flat (E*gen 2) j)+
  X 1*X 2*C (flat (E*gen 0*gen 1) j)+X 1*X 3*C (flat (E*gen 0*gen 2) j)+
  X 2*X 3*C (flat (E*gen 1*gen 2) j)+X 1*X 2*X 3*C (flat (E*gen 0*gen 1*gen 2) j))

theorem eval_coords (v:Fin 4→ℚ) (j:Fin 4):
    eval v (coords j)=(1+v 0)*flat (panel (v 1) (v 2) (v 3)) j:=by
  simp only [coords,map_mul,map_add,map_one,eval_X,eval_C]
  simp only [panel,axis,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one]
  dsimp only [flat,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring

def directions (i:Fin 4):M:=![E,E*gen 0,E*gen 1,E*gen 2] i

theorem origin (i j:Fin 4):eval (fun _=>0) (jac coords i j)=flat (directions i) j:=by
  fin_cases i <;> simp [jac,coords,directions]

def tangent:Matrix (Fin 4) (Fin 4) ℚ:=!![5,-2,-2,1;1786,-741,-779,323;2432,-1008,-898,372;2388,-986,-1008,416]

theorem numeric (i j:Fin 4):flat (directions i) j=tangent i j:=by
  obtain ⟨h0,h1,h2,h3⟩:=PermissionUniversalPath.entries
  fin_cases i <;> fin_cases j <;> norm_num [flat,positions,directions,tangent,E,gen,base,
    PermissionClauseTransfer.data,PermissionClauseTransfer.boolIndex,Matrix.mul_apply,Matrix.sub_apply,Matrix.one_apply,pow_two,h0,h1,h2,h3,Matrix.cons_val_two,Matrix.cons_val_three]

theorem determinant:tangent.det=266684:=by
  let minor_:Fin 4→Matrix (Fin 3) (Fin 3) ℚ:=![!![-741,-779,323;-1008,-898,372;-986,-1008,416],!![1786,-779,323;2432,-898,372;2388,-1008,416],!![1786,-741,323;2432,-1008,372;2388,-986,416],!![1786,-741,-779;2432,-1008,-898;2388,-986,-1008]]
  let det_:Fin 4→ℚ:=![226556,-546744,548416,-1324224]
  have each (j:Fin 4):tangent.submatrix Fin.succ j.succAbove=minor_ j:=by
    ext i k;fin_cases j <;> fin_cases i <;> fin_cases k <;> rfl
  have value (j:Fin 4):(minor_ j).det=det_ j:=by
    fin_cases j <;> rw [Matrix.det_fin_three] <;> norm_num [minor_,det_,Matrix.cons_val_two]
  rw [Matrix.det_succ_row_zero];simp_rw [each,value]
  norm_num [Fin.sum_univ_four,tangent,det_,Matrix.cons_val_two,Matrix.cons_val_three]

theorem regular:(jac coords).det≠0:=by
  intro zero
  let ev:R→+*ℚ:=eval (fun _=>0)
  have matrix:ev.mapMatrix (jac coords)=tangent:=by ext i j;exact (origin i j).trans (numeric i j)
  have eq:=congrArg ev zero
  rw [ev.map_det,matrix,map_zero,determinant] at eq
  norm_num at eq

#print axioms eval_coords
#print axioms regular
end Paper7.PermissionTransferCoordinates
