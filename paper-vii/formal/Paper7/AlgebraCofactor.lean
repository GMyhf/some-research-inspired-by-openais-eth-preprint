import Paper7.AlgebraMinorSelection
import Paper7.AlgebraMinorHeight

/-! A sparse signed-maximal-minor vector annihilates all the original
integer rows, and its target evaluation has exactly the selected nonzero
determinant's valuation. -/

namespace Paper7.NativeMinor

open Matrix Finset Submodule Module
open scoped BigOperators

variable {R C : Type} [Fintype C]

theorem certificate (M : R→C→ℤ) (z : C→ℤ) (B : ℕ)
    (outside : (fun c => (z c:ℚ))∉span ℚ (Set.range (fun i c => (M i c:ℚ))))
    (height : ∀i c,(M i c).natAbs≤2^B) (binary : ∀c,(z c).natAbs≤1) :
    ∃ (r : ℕ) (cols : Fin (r+1)→C) (w : Fin (r+1)→ℤ),
      r=finrank ℚ (span ℚ (Set.range (fun i c => (M i c:ℚ)))) ∧ r<Fintype.card C ∧
      (∀i,∑j,w j*M i (cols j)=0) ∧ (∑j,w j*z (cols j))≠0 ∧
      (padicValInt 2 (∑j,w j*z (cols j)):ℝ)≤(r:ℝ)*B+((r+1:ℕ):ℝ)/2*Real.logb 2 (r+1:ℕ) := by
  classical
  let MQ (i : R) (c : C) := (M i c:ℚ)
  let Z (c : C) := (z c:ℚ)
  obtain ⟨r,i,c,hr,hsize,sp,hn⟩ := distinguished MQ Z outside
  let G (v : C→ℤ) : Matrix (Fin (r+1)) (Fin (r+1)) ℤ := fun l k =>
    Fin.cases (v (c k)) (fun j => M (i j) (c k)) l
  have hmap : (G z).map (Int.castRingHom ℚ) =
      (Matrix.of (fun j k => (Fin.cons Z (MQ ∘ i) : Fin (r+1)→C→ℚ) j (c k))) := by
    ext j k; exact Fin.cases rfl (fun _ => rfl) j
  have hdet : (G z).det≠0 := by
    intro bad
    apply hn
    rw [←hmap]
    exact ((Int.castRingHom ℚ).map_det (G z)).symm.trans (by rw [bad,map_zero])
  let w (j : Fin (r+1)) := (-1:ℤ)^j.val*((G z).submatrix Fin.succ j.succAbove).det
  have expansion (v : C→ℤ) : (G v).det=∑j,w j*v (c j) := by
    rw [det_succ_row_zero]
    apply sum_congr rfl
    intro j _
    change (-1:ℤ)^j.val*v (c j)*((G z).submatrix Fin.succ j.succAbove).det=_
    dsimp only [w]; ring
  let l : (C→ℚ) →ₗ[ℚ] ℚ := ∑j,(w j:ℚ) • LinearMap.proj (R:=ℚ) (φ:=fun _:C => ℚ) (c j)
  have value (v : C→ℤ) : l (fun t => (v t:ℚ))=(((G v).det:ℤ):ℚ) := by
    rw [expansion]; simp [l,LinearMap.sum_apply,smul_eq_mul]
  have kill : span ℚ (Set.range (MQ ∘ i))≤LinearMap.ker l := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change l (fun c => (M (i j) c:ℚ))=0
    rw [value,Matrix.det_zero_of_row_eq (i:=0) (j:=j.succ) (Fin.succ_ne_zero _).symm (by rfl)]
    simp
  rw [sp] at kill
  have rows (a : R) : ∑j,w j*M a (c j)=0 := by
    have H := kill (subset_span (Set.mem_range_self a))
    change l (fun t => (M a t:ℚ))=0 at H
    rw [value,expansion] at H
    exact_mod_cast H
  refine ⟨r,c,w,hr,hsize,rows,?_,?_⟩
  · rwa [←expansion]
  · rw [←expansion]
    exact valuation_height (G z) hdet (fun j => binary _) (fun a j => height (i a) (c j))

#print axioms certificate

end Paper7.NativeMinor
