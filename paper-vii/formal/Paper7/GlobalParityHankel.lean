import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank

/-! GB7. The actual moment Hankel matrix on any support of size at
most t has rank exactly its support size, including in characteristic
two and for support containing zero. -/
namespace Paper7.GlobalParityHankel
open Matrix Finset
open scoped Matrix
variable {K:Type*} [Field K]
def moment {W:Type*} [Fintype W] (a:W→K) (j:ℕ):K:=∑x,a x^j
def hankel {W:Type*} [Fintype W] (a:W→K) (t:ℕ):Matrix (Fin t) (Fin t) K:=fun i j=>moment a (i.val+j.val)
def evaluation {W:Type*} (a:W→K) (t:ℕ):Matrix (Fin t) W K:=fun i x=>a x^i.val
theorem gram {W:Type*} [Fintype W] (a:W→K) (t:ℕ):
    hankel a t=evaluation a t*(evaluation a t)ᵀ:=by
  ext i j;unfold hankel moment;rw [Matrix.mul_apply];apply sum_congr rfl;intro x _
  exact pow_add ..

theorem restrict_rank {r t:ℕ} (B:Matrix (Fin t) (Fin t) K) (f:Fin r→Fin t):
    (B.submatrix f f).rank≤B.rank:=by
  let P:=B.submatrix f (Equiv.refl _)
  have h₁:=Matrix.rank_submatrix_le f (Equiv.refl _) B
  have h₂:=Matrix.rank_submatrix_le f (Equiv.refl _) Pᵀ
  have eq:(Pᵀ.submatrix f (Equiv.refl _))ᵀ=B.submatrix f f:=rfl
  rw [←eq,Matrix.rank_transpose]
  exact h₂.trans ((Matrix.rank_transpose P).le.trans h₁)

theorem recovery_fin {c t:ℕ} (a:Fin c→K) (unique_:Function.Injective a) (promise:c≤t):
    (hankel a t).rank=c:=by
  let e:Fin c→Fin t:=Fin.castLE promise
  let B:=hankel a t;let V:=Matrix.vandermonde a
  have principal:B.submatrix e e=Vᵀ*V:=by
    ext i j;change (∑x,a x^(i.val+j.val))=(Vᵀ*V) i j
    rw [Matrix.mul_apply];apply sum_congr rfl;intro _ _;exact pow_add ..
  have nonzero_:V.det≠0:=Matrix.det_vandermonde_ne_zero_iff.mpr unique_
  have full:(Vᵀ*V).rank=c:=by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det V Vᵀ (isUnit_iff_ne_zero.mpr nonzero_),Matrix.rank_transpose,
      Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr nonzero_)),Fintype.card_fin]
  have lower:=restrict_rank B e;rw [principal,full] at lower
  apply le_antisymm _ lower
  change (hankel a t).rank≤c
  rw [gram];exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem recovery {W:Type*} [Fintype W] (a:W→K) (unique_:Function.Injective a) (t:ℕ) (promise:Fintype.card W≤t):
    (hankel a t).rank=Fintype.card W:=by
  let e:Fin (Fintype.card W)≃W:=(Fintype.equivFin W).symm
  have same:hankel (a∘e) t=hankel a t:=by ext i j;exact e.sum_comp (fun x=>a x^(i.val+j.val))
  exact same ▸ recovery_fin (a∘e) (unique_.comp e.injective) promise

#print axioms recovery
end Paper7.GlobalParityHankel
