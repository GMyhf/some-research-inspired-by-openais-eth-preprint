import Paper7.AlgebraPermissionGaussianMinors

/-! An actual integer Bareiss update. The division is exact because
the updated entry is a bordered minor of the original input. -/
namespace Paper7.PermissionGaussianStep
open Matrix PermissionGaussianSchur PermissionGaussianMinors
open scoped Classical Matrix

def numerator (A:ZSquare (n+1)) (i j:Fin n):ℤ:=
  A 0 0*A i.succ j.succ-A i.succ 0*A 0 j.succ
def step (A:ZSquare (n+1)) (d:ℤ):ZSquare n:=fun i j=>numerator A i j/d

theorem pivot (A:ZSquare (n+1)) {d:ℤ} (hd:d≠0): (A 0 0:ℚ)=(d:ℚ)*divide A d 0 0:=by
  have hd':(d:ℚ)≠0:=by exact_mod_cast hd
  unfold divide;field_simp

theorem nonzero (A:ZSquare (n+1)) {d:ℤ} (hd:d≠0) (hp:A 0 0≠0):divide A d 0 0≠0:=by
  exact div_ne_zero (by exact_mod_cast hp) (by exact_mod_cast hd)

theorem scaled (A:ZSquare (n+1)) {d:ℤ} (hd:d≠0) (hp:A 0 0≠0) (i j:Fin n):
    (d:ℚ)*((A 0 0:ℚ)*schur (divide A d) i j)=(numerator A i j:ℚ):=by
  have hd':(d:ℚ)≠0:=by exact_mod_cast hd
  have hp':(A 0 0:ℚ)≠0:=by exact_mod_cast hp
  simp only [divide,schur,numerator,Int.cast_sub,Int.cast_mul]
  field_simp

theorem entry {A:ZSquare (n+1)} (inv:Minors Z (divide A d) k d) (hd:d≠0) (hp:A 0 0≠0)
    (i j:Fin n):d∣numerator A i j ∧
      (step A d i j:ℚ)=(A 0 0:ℚ)*schur (divide A d) i j:=by
  obtain ⟨r,c,eq⟩:=cell (first inv (nonzero A hd hp) (A 0 0) (pivot A hd)) i j
  let z:ℤ:=(Z.submatrix r c).det
  have hz:(z:ℚ)=(A 0 0:ℚ)*schur (divide A d) i j:=eq
  have prod:d*z=numerator A i j:=by exact_mod_cast (show (d:ℚ)*(z:ℚ)=(numerator A i j:ℚ) by rw [hz,scaled A hd hp])
  refine ⟨⟨z,prod.symm⟩,?_⟩
  rw [step,←prod,Int.mul_ediv_cancel_left _ hd]
  exact hz

theorem values {A:ZSquare (n+1)} (inv:Minors Z (divide A d) k d) (hd:d≠0) (hp:A 0 0≠0):
    divide (step A d) (A 0 0)=schur (divide A d):=by
  have hp':(A 0 0:ℚ)≠0:=by exact_mod_cast hp
  ext i j
  change (step A d i j:ℚ)/(A 0 0:ℚ)=_
  rw [(entry inv hd hp i j).2];field_simp

theorem next {A:ZSquare (n+1)} (inv:Minors Z (divide A d) k d) (hd:d≠0) (hp:A 0 0≠0):
    Minors Z (divide (step A d) (A 0 0)) (k+1) (A 0 0):=by
  rw [values inv hd hp];exact first inv (nonzero A hd hp) _ (pivot A hd)

#print axioms entry
#print axioms values
#print axioms next
end Paper7.PermissionGaussianStep
