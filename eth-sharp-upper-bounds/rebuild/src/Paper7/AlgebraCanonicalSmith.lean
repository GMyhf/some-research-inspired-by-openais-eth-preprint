import Paper7.AlgebraCanonicalLift
import Paper7.AlgebraInnerRank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Integral basis changes for the selected P5 matrix. A reversed tail
column ordering makes its first Schur complement triangular modulo two. -/

namespace Paper7.CanonicalLift

open AlgebraCapacity Filtered
open scoped BigOperators Matrix

variable {R K : Type*} [CommRing R] [Field K]

def cyclic (R : Type*) [CommRing R] (q : ℕ) : Matrix (Fin q) (Fin q) R :=
  fun i j => 1+(2*(q : R))*((i.val+j.val)%q : ℕ)

private def perm (n : ℕ) : Fin (n+1) ≃ Fin (n+1) where
  toFun := Fin.cons 0 (fun j => j.rev.succ)
  invFun := Fin.cons 0 (fun j => j.rev.succ)
  left_inv z := by cases z using Fin.cases <;> simp
  right_inv z := by cases z using Fin.cases <;> simp

private def lower (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => (if j ≤ i then 1 else 0)+2*(i.succ.val : R)*((j.rev.succ.val : ℕ) : R)

private theorem lower_unit (φ : R →+* K) (h₂ : (2:K)=0)
    (detect : ∀x, φ x≠0 → IsUnit x) (n : ℕ) : IsUnit (lower (R:=R) n) := by
  classical
  let E := lower (R:=R) n
  have he (i j : Fin n) : E.map φ i j=(if j ≤ i then 1 else 0 : K) := by
    have hφ : φ 2=0 := by rw [map_ofNat,h₂]
    by_cases h : j ≤ i <;> simp [E,lower,h,hφ]
  have ht : (E.map φ).BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact (he i j).trans (if_neg (not_le.mpr (show i<j from hij)))
  apply (Matrix.isUnit_iff_isUnit_det E).mpr
  apply detect
  rw [φ.map_det]
  change (E.map φ).det≠0
  rw [Matrix.det_of_lowerTriangular _ ht]
  simp only [he,le_refl,if_true,Finset.prod_const_one,ne_eq,one_ne_zero,not_false_eq_true]

private noncomputable def unitAction {n : ℕ} (u : (Matrix (Fin n) (Fin n) R)ˣ) :
    (Fin n → R) ≃ₗ[R] (Fin n → R) where
  toLinearMap := (u.val).mulVecLin
  invFun := (↑u⁻¹ : Matrix (Fin n) (Fin n) R).mulVec
  left_inv z := by change (↑u⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ (u.val *ᵥ z)=z; rw [Matrix.mulVec_mulVec,u.inv_mul,Matrix.one_mulVec]
  right_inv z := by change u.val *ᵥ ((↑u⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ z)=z; rw [Matrix.mulVec_mulVec,u.mul_inv,Matrix.one_mulVec]

private theorem schur (n : ℕ) (i j : Fin n) :
    cyclic R (n+1) i.succ j.rev.succ -
      (1+2*((n+1 : ℕ) : R)*i.succ.val)*(1+2*((n+1 : ℕ) : R)*j.rev.succ.val) =
      -(2*((n+1 : ℕ) : R)*((n+1 : ℕ) : R))*lower n i j := by
  let u := i.succ.val
  let v := j.rev.succ.val
  have hi := i.isLt
  have hj := j.isLt
  have h₁ : u=i.val+1 := rfl
  have h₂ : v=n-(j.val+1)+1 := rfl
  have hlt : u+v<2*(n+1) := by omega
  change 1+(2*((n+1 : ℕ) : R))*((u+v)%(n+1) : ℕ)-
      (1+2*((n+1 : ℕ) : R)*u)*(1+2*((n+1 : ℕ) : R)*v)=_
  by_cases hh : j ≤ i
  · have hv : n+1 ≤ u+v := by have := Fin.le_iff_val_le_val.mp hh; omega
    rw [Nat.mod_eq_sub_mod hv,Nat.mod_eq_of_lt (by omega),Nat.cast_sub hv,Nat.cast_add u v]
    simp only [lower,if_pos hh]
    change _ = -(2*((n+1 : ℕ) : R)*((n+1 : ℕ) : R))*(1+2*u*v)
    ring
  · have hv : u+v<n+1 := by have := Fin.lt_iff_val_lt_val.mp (lt_of_not_ge hh); omega
    rw [Nat.mod_eq_of_lt hv,Nat.cast_add u v]
    simp only [lower,if_neg hh,zero_add]
    change _ = -(2*((n+1 : ℕ) : R)*((n+1 : ℕ) : R))*(2*u*v)
    ring

def scaled (R : Type*) [CommRing R] (q : ℕ) (scale : R) : Matrix (Fin q) (Fin q) R :=
  fun i j => scale*cyclic R q i j

theorem cyclic_smith (φ : R →+* K) (h₂ : (2:K)=0) (detect : ∀x, φ x≠0 → IsUnit x)
    (n : ℕ) (s : R) : ∃ t : RectSmith (scaled R (n+1) s),
      ∃ e : Fin t.k ≃ Fin (n+1), ∀ i, t.weight i =
        if e i=0 then s else -(s*(2*((n+1 : ℕ) : R)*((n+1 : ℕ) : R))) := by
  classical
  obtain ⟨u,hu⟩ := lower_unit φ h₂ detect n
  let N : R := (n+1 : ℕ)
  let M : Matrix (Fin (n+1)) (Fin (n+1)) R := fun i j => cyclic R (n+1) i (perm n j)
  let c (i : Fin n) : R := 1+2*N*i.succ.val
  let r (j : Fin n) : R := 1+2*N*j.rev.succ.val
  have h00 : M 0 0=1 := by simp [M,perm,cyclic]
  have hc (i : Fin n) : M i.succ 0=M 0 0*c i := by
    rw [h00,one_mul]
    change 1+2*N*((i.succ.val+0)%(n+1) : ℕ)=_
    rw [Nat.add_zero,Nat.mod_eq_of_lt i.succ.isLt]
  have hr (j : Fin n) : M 0 j.succ=M 0 0*r j := by
    rw [h00,one_mul]
    change 1+2*N*((0+j.rev.succ.val)%(n+1) : ℕ)=_
    rw [Nat.zero_add,Nat.mod_eq_of_lt j.rev.succ.isLt]
  let L := pivotChange c (LinearEquiv.refl R (Fin n → R))
  let V := (reorder (R:=R) (perm n)).trans (pivotChange r (unitAction u))
  let w : Fin (n+1) → R := Fin.cons s (fun _ => -(s*(2*N*N)))
  have hw (i) : w i = if i=0 then s else -(s*(2*N*N)) := by cases i using Fin.cases <;> simp [w]
  refine ⟨⟨n+1,Function.Embedding.refl _,Function.Embedding.refl _,L,V,w,?_,?_,?_⟩,Equiv.refl _,hw⟩
  · intro i j hij
    by_cases hi : i=0
    · rw [hw,if_pos hi,hw]; split <;> simp
    · have hj : j≠0 := by intro h; subst j; exact hi (Fin.le_zero_iff.mp hij)
      rw [hw,hw,if_neg hi,if_neg hj]
  · intro z hx i
    have hs : z∣s := by simpa [scaled,cyclic] using hx 0 0
    rw [hw]; split
    · exact hs
    · exact dvd_neg.mpr (dvd_mul_of_dvd_left hs _)
  · intro x y
    let y' := reorder (R:=R) (perm n) y
    have hperm : rectPair M x y'=rectPair (cyclic R (n+1)) x y := by
      unfold rectPair; apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp (perm n) (fun j => cyclic R (n+1) i j*x i*y j)
    have hscale : rectPair (scaled R (n+1) s) x y=s*rectPair (cyclic R (n+1)) x y := by
      simp only [scaled,rectPair,Finset.mul_sum,mul_assoc]
    have hlow (i j : Fin n) : M i.succ j.succ-M 0 0*c i*r j= -(2*N*N)*(u.val i j) := by
      rw [h00,one_mul,hu]
      exact schur _ _ _
    rw [hscale,← hperm,rect_pivot_identity M c r hc hr,h00,one_mul, mul_add,Fin.sum_univ_succ]
    change _ +s*rectPair _ _ _ = s*(x 0+∑i,c i*x i.succ)*(y' 0+∑j,r j*y' j.succ) +
      ∑i : Fin n, -(s*(2*N*N))*x i.succ*(u.val *ᵥ (fun j => y' j.succ)) i
    congr 1
    · ring
    · simp only [h00,one_mul] at hlow
      simp only [rectPair,Matrix.mulVec,dotProduct,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [one_mul]
      rw [hlow]; ring

#print axioms cyclic_smith

end Paper7.CanonicalLift
