import Paper7.AlgebraRectSmith

/-! Full-rank factors of the rectangular Smith decomposition. The outer
and inner factors have actual one-sided inverses at every precision. -/

namespace Paper7.AlgebraCapacity

open scoped BigOperators Matrix

variable {R : Type*} [CommRing R]

def coordMatrix {n : ℕ} (e : (Fin n → R) ≃ₗ[R] (Fin n → R)) : Matrix (Fin n) (Fin n) R :=
  LinearMap.toMatrix' e.toLinearMap

@[simp] theorem coord_apply {n : ℕ} (e : (Fin n → R) ≃ₗ[R] (Fin n → R)) (i j) :
    coordMatrix e i j=e (Pi.single j 1) i := by
  rw [coordMatrix,LinearMap.toMatrix'_apply]
  apply congrArg (fun z => e z i)
  funext a
  exact (Pi.single_apply j 1 a).symm

@[simp] theorem coord_inverse {n : ℕ} (e : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    coordMatrix e * coordMatrix e.symm = 1 := by
  rw [coordMatrix,coordMatrix,← LinearMap.toMatrix'_comp]
  exact congrArg LinearMap.toMatrix' (show e.toLinearMap.comp e.symm.toLinearMap=LinearMap.id from
    LinearMap.ext (fun x => e.apply_symm_apply x)) |>.trans LinearMap.toMatrix'_id

def includeM {m k : ℕ} (r : Fin k ↪ Fin m) : Matrix (Fin m) (Fin k) R :=
  fun i j => if i=r j then 1 else 0

@[simp] theorem mul_include {n m k : ℕ} (A : Matrix (Fin n) (Fin m) R) (r : Fin k ↪ Fin m)
    (i : Fin n) (j : Fin k) : (A*includeM (R:=R) r) i j=A i (r j) := by
  simp [Matrix.mul_apply,includeM,mul_ite]

@[simp] theorem select_mul {n m k : ℕ} (A : Matrix (Fin m) (Fin n) R) (r : Fin k ↪ Fin m)
    (i : Fin k) (j : Fin n) : ((includeM (R:=R) r)ᵀ*A) i j=A (r i) j := by
  simp [Matrix.mul_apply,includeM,ite_mul]

@[simp] theorem select_inject {n k : ℕ} (r : Fin k ↪ Fin n) :
    (includeM (R:=R) r : Matrix (Fin n) (Fin k) R)ᵀ * includeM (R:=R) r = 1 := by
  ext i j
  simp [includeM,Matrix.one_apply,eq_comm]

namespace RectSmith

variable {m n : ℕ} {P : Matrix (Fin m) (Fin n) R}

def outer (t : RectSmith P) := (coordMatrix t.left)ᵀ*includeM (R:=R) t.row
def inner (t : RectSmith P) := (includeM (R:=R) t.col)ᵀ*coordMatrix t.right
def outerInv (t : RectSmith P) := (includeM (R:=R) t.row)ᵀ*(coordMatrix t.left.symm)ᵀ
def innerInv (t : RectSmith P) := coordMatrix t.right.symm*includeM (R:=R) t.col

theorem full_decomposition (t : RectSmith P) :
    P=t.outer * Matrix.diagonal t.weight * t.inner := by
  ext i j
  rw [Matrix.mul_apply]
  simpa [outer,inner,Matrix.mul_diagonal,Matrix.transpose_apply,mul_comm,mul_left_comm,mul_assoc]
    using rect_entries t i j

@[simp] theorem outer_left_inverse (t : RectSmith P) : t.outerInv*t.outer=1 := by
  change (_*_)*(_*_) = _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (coordMatrix t.left.symm)ᵀ,
    ← Matrix.transpose_mul,coord_inverse,Matrix.transpose_one,Matrix.one_mul,select_inject]

@[simp] theorem inner_right_inverse (t : RectSmith P) : t.inner*t.innerInv=1 := by
  change (_*_)*(_*_) = _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (coordMatrix t.right),
    coord_inverse,Matrix.one_mul,select_inject]

theorem read_all {m' n' : ℕ} {Q : Matrix (Fin m') (Fin n') R} (t : RectSmith P) (u : RectSmith Q)
    (Z : Matrix (Fin t.k) (Fin u.k) R) :
    t.inner * (t.innerInv*Z*u.innerInvᵀ) * u.innerᵀ = Z := by
  have h := congrArg Matrix.transpose u.inner_right_inverse
  simp only [Matrix.transpose_mul,Matrix.transpose_one] at h
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,t.inner_right_inverse,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one]

def middle {m' n' : ℕ} {Q : Matrix (Fin m') (Fin n') R} (t : RectSmith P) (u : RectSmith Q)
    (B : Matrix (Fin n) (Fin n') R) :=
  Matrix.diagonal t.weight * (t.inner*B*u.innerᵀ) * Matrix.diagonal u.weight

theorem observe {m' n' : ℕ} {Q : Matrix (Fin m') (Fin n') R} (t : RectSmith P) (u : RectSmith Q)
    (B : Matrix (Fin n) (Fin n') R) :
    P*B*Qᵀ=t.outer*(t.middle u B)*u.outerᵀ := by
  conv_lhs => rw [t.full_decomposition,u.full_decomposition]
  simp only [middle,Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.mul_assoc]

theorem see_middle_iff {m' n' : ℕ} {Q : Matrix (Fin m') (Fin n') R} (t : RectSmith P) (u : RectSmith Q)
    (B C : Matrix (Fin n) (Fin n') R) : P*B*Qᵀ=P*C*Qᵀ ↔ t.middle u B=t.middle u C := by
  rw [t.observe u B,t.observe u C]
  constructor
  · intro h
    have hW := congrArg (fun X => t.outerInv*X*u.outerInvᵀ) h
    have hU := congrArg Matrix.transpose u.outer_left_inverse
    simp only [Matrix.transpose_mul,Matrix.transpose_one] at hU
    have undo Z : t.outerInv*(t.outer*Z*u.outerᵀ)*u.outerInvᵀ = Z := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,t.outer_left_inverse,Matrix.one_mul,Matrix.mul_assoc,hU,Matrix.mul_one]
    exact (undo _).symm.trans (hW.trans (undo _))
  · intro h; rw [h]

end RectSmith

#print axioms RectSmith.full_decomposition
#print axioms RectSmith.read_all
#print axioms RectSmith.see_middle_iff

end Paper7.AlgebraCapacity
