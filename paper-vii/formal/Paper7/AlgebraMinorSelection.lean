import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Maximal row selections and a nonzero square minor, preserving the
actual row and column indices. -/

namespace Paper7.NativeMinor

open Finset Matrix Module Submodule Set
open scoped BigOperators Matrix

variable {C R : Type} [Fintype C]

theorem rows (M : R→C→ℚ) :
    ∃ (r : ℕ) (i : Fin r→R),Function.Injective i ∧
      span ℚ (Set.range (M ∘ i))=span ℚ (Set.range M) ∧ LinearIndependent ℚ (M ∘ i) ∧
        r=finrank ℚ (span ℚ (Set.range M)) := by
  classical
  obtain ⟨L,f,hf,sp,li⟩ := exists_linearIndependent' ℚ M
  letI : Finite L := by
    by_contra! h
    haveI : Infinite L := h
    exact Module.Finite.not_linearIndependent_of_infinite _ li
  letI := Fintype.ofFinite L
  let e := (Fintype.equivFin L).symm
  have he : Set.range (M ∘ (f ∘ e))=Set.range (M ∘ f) := by
    rw [←Function.comp_assoc,Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
  refine ⟨Fintype.card L,f ∘ e,hf.comp e.injective,by rw [he,sp],li.comp e e.injective,?_⟩
  rw [←sp]
  exact linearIndependent_iff_card_eq_finrank_span.mp li

private theorem det_of_cols {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (li : LinearIndependent ℚ M.col) : M.det≠0 := by
  intro h
  obtain ⟨z,hz,zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hz
  funext i
  apply (linearIndependent_iff'.mp li) Finset.univ z _ i (mem_univ i)
  funext j
  simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.col,mul_comm] using congrFun zero j

theorem minor {n : ℕ} (M : Matrix (Fin n) C ℚ) (li : LinearIndependent ℚ M.row) :
    ∃c : Fin n→C, Function.Injective c ∧ (M.submatrix id c).det≠0 := by
  classical
  obtain ⟨L,f,hf,sp,lc⟩ := exists_linearIndependent' ℚ M.col
  letI := Finite.of_injective f hf
  letI := Fintype.ofFinite L
  have hc : Fintype.card L=n := calc
    _ = finrank ℚ (span ℚ (Set.range (M.col ∘ f))) := linearIndependent_iff_card_eq_finrank_span.mp lc
    _ = finrank ℚ (span ℚ (Set.range M.col)) := by rw [sp]
    _ = M.rank := M.rank_eq_finrank_span_cols.symm
    _ = n := by simpa using li.rank_matrix
  let e : Fin n ≃ L := Fintype.equivOfCardEq (by simpa using hc.symm)
  refine ⟨f ∘ e,hf.comp e.injective,det_of_cols _ ?_⟩
  exact lc.comp e e.injective

/-- Add the distinguished evaluation row to an actual row basis. A genuine
nonzero (r+1) square minor witnesses its independence over the rationals. -/
theorem distinguished (M : R→C→ℚ) (z : C→ℚ) (hz : z∉span ℚ (Set.range M)) :
    ∃ (r : ℕ) (i : Fin r→R) (c : Fin (r+1)→C),
      r=finrank ℚ (span ℚ (Set.range M)) ∧ r<Fintype.card C ∧
      span ℚ (Set.range (M ∘ i))=span ℚ (Set.range M) ∧
      ((Matrix.of (fun j k => (Fin.cons z (M ∘ i) : Fin (r+1)→C→ℚ) j (c k))) : Matrix (Fin (r+1)) (Fin (r+1)) ℚ).det≠0 := by
  obtain ⟨r,i,_,sp,li,hr⟩ := rows M
  let A : Matrix (Fin (r+1)) C ℚ := Fin.cons z (M ∘ i)
  have hli : LinearIndependent ℚ A.row := linearIndependent_fin_cons.mpr ⟨li,by rw [sp]; exact hz⟩
  obtain ⟨c,hc,det⟩ := minor A hli
  refine ⟨r,i,c,hr,?_,sp,det⟩
  exact_mod_cast (show r+1≤Fintype.card C from by simpa using Fintype.card_le_of_injective c hc)

#print axioms rows
#print axioms minor
#print axioms distinguished

end Paper7.NativeMinor
