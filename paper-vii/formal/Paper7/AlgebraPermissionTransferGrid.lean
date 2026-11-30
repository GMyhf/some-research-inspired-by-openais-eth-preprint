import Paper7.AlgebraPermissionTransferLine

/-! Extend vanishing from the three finite power grids to the full
rational product of their affine pencils, without choosing eigenvectors. -/
namespace Paper7.PermissionTransferGrid
open Finset MvPolynomial PermissionTransferAxis PermissionTransferLine
open scoped BigOperators Classical

def positions (j:Fin 4):Bool×Bool:=![(false,false),(false,true),(true,false),(true,true)] j
def flat {R:Type} (A:Matrix Bool Bool R) (j:Fin 4):R:=A (positions j).1 (positions j).2
def E:M:=fun i j=>(PermissionUniversalPath.mat i j:ℚ)
def axis (i:Fin 3) (t:ℚ):M:=1+t • gen i
def grid (k l m:ℕ):M:=E*base 0^(2*k)*base 1^(2*l)*base 2^(2*m)
def panel (x y z:ℚ):M:=E*axis 0 x*axis 1 y*axis 2 z

theorem slice (L R:M) (i:Fin 3) (t:ℚ):L*axis i t*R=L*R+t • (L*gen i*R):=by
  rw [axis,mul_add,mul_one,mul_smul_comm,add_mul,smul_mul_assoc]

theorem axis_full (p:MvPolynomial (Fin 4) ℚ) (hp:Hom p h) (i:Fin 3) (L R:M)
    (hz:∀k:Fin (h+1),eval (flat (L*axis i (point i k.val)*R)) p=0):
    ∀t:ℚ,eval (flat (L*axis i t*R)) p=0:=by
  have eq (t:ℚ):flat (L*axis i t*R)=fun j=>flat (L*R) j+t*flat (L*gen i*R) j:=by rw [slice];rfl
  simp_rw [eq] at hz ⊢
  exact extend p hp _ _ i hz

theorem normalize (k l m:ℕ):grid k l m=
    ((co (step 0) k).1*(co (step 1) l).1*(co (step 2) m).1) •
      panel (point 0 k) (point 1 l) (point 2 m):=by
  unfold grid;rw [normalized 0,normalized 1,normalized 2]
  simp only [mul_smul_comm,smul_mul_assoc,smul_smul,panel,axis];congr 1;ring

theorem dense_panel (p:MvPolynomial (Fin 4) ℚ) (hp:Hom p h)
    (hz:∀k l m:Fin (h+1),eval (flat (grid k.val l.val m.val)) p=0):
    ∀x y z:ℚ,eval (flat (panel x y z)) p=0:=by
  have lattice (k l m:Fin (h+1)):eval (flat (panel (point 0 k.val) (point 1 l.val) (point 2 m.val))) p=0:=by
    have e:=hz k l m;rw [normalize] at e
    let c:ℚ:=(co (step 0) k.val).1*(co (step 1) l.val).1*(co (step 2) m.val).1
    change eval (fun j=>c*flat (panel _ _ _) j) p=0 at e
    rw [scale p hp] at e
    have non:0<c:=mul_pos (mul_pos (pos (positive 0) k.val).1 (pos (positive 1) l.val).1) (pos (positive 2) m.val).1
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero h non.ne')
  have first (l m:Fin (h+1)) (x:ℚ):eval (flat (panel x (point 1 l.val) (point 2 m.val))) p=0:=by
    let R:=axis 1 (point 1 l.val)*axis 2 (point 2 m.val)
    have ext:=axis_full p hp 0 E R (fun k=>by simpa [R,panel,mul_assoc] using lattice k l m)
    simpa [R,panel,mul_assoc] using ext x
  have second (m:Fin (h+1)) (x y:ℚ):eval (flat (panel x y (point 2 m.val))) p=0:=
    axis_full p hp 1 (E*axis 0 x) (axis 2 (point 2 m.val)) (fun l=>first l m x) y
  intro x y z
  have ext:=axis_full p hp 2 (E*axis 0 x*axis 1 y) 1 (fun m=>by simpa [panel] using second m x y)
  simpa [panel] using ext z

#print axioms axis_full
#print axioms normalize
#print axioms dense_panel
end Paper7.PermissionTransferGrid
