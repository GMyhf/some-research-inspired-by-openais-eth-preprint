import Paper7.ExternalGateSupportScan
import Paper7.AlgebraWordIdentities
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! In a one-channel word product the two-variable mask kernel is the
coefficient table of the same finite Boolean gate. This identifies its
two Möbius transformations with the two sides of the gate's submask sum. -/

noncomputable section

namespace Paper7.ExternalPrice.WordProduct

open Finset MaskRank SignalPrice
open scoped BigOperators Classical

abbrev Bit (P : ℕ) := Fin 1 × Fin P

def table (P d : ℕ) : Matrix (Mask 1 P) (Mask 1 P) F₂ :=
  fun u v => Word.chi d (MaskRank.count (fun _ : Fin 1 => 0) u v)

def gate (P d : ℕ) (t : Finset (Bit P ⊕ Bit P)) := table P d t.toLeft t.toRight

/-- The literal finite-word output includes the specified working precision. -/
theorem actual_inputs {P d : ℕ} (hd : d < 2^P) (x y : Fin (2^P)) :
    gate P d ((digits (fun _ : Fin 1 => x)).disjSum (digits (fun _ : Fin 1 => y))) =
      Word.chi d ((x.val*y.val) % 2^P) := by
  rw [Word.truncate hd]
  simp [gate,table,MaskRank.count,numeric_digits]

theorem split_coefficient {B : Type} [Fintype B] [DecidableEq B]
    (M : Matrix (Finset B) (Finset B) F₂) (a b : Finset B) :
    Word.coefficient (fun s : Finset (B ⊕ B) => M s.toLeft s.toRight) (a.disjSum b) =
      transform M a b := by
  rw [← GateScan.row_value,GateScan.row,Prod.fst_sum,transform_formula]
  let e := (Finset.sumEquiv (α := B) (β := B)).symm.toEquiv
  have rectangle : (a.powerset ×ˢ b.powerset).map e.toEmbedding = (a.disjSum b).powerset := by
    ext s
    simp only [mem_map_equiv,mem_product,mem_powerset,subset_disjSum]
    rfl
  rw [← rectangle,sum_map,sum_product]
  simp [e]

/-- A bit-mask entry of (5) is exactly the entry measured by the
finite truth-table scan of (9), at the two original operand masks. -/
theorem computed_matrix (P d : ℕ) (a b : Mask 1 P) :
    (GateScan.row (gate P d) (a.disjSum b)).1 = transform (table P d) a b :=
  (GateScan.row_value _ _).trans (split_coefficient _ a b)

theorem computed_rank (P d : ℕ) :
    Matrix.rank (show Matrix (Mask 1 P) (Mask 1 P) F₂ from
      fun a b => (GateScan.row (gate P d) (a.disjSum b)).1) = (table P d).rank := by
  have same : (show Matrix (Mask 1 P) (Mask 1 P) F₂ from
      fun a b => (GateScan.row (gate P d) (a.disjSum b)).1) =
      transform (table P d) := by funext a b; exact computed_matrix P d a b
  rw [same,transform_rank]

theorem split_mask {B : Type} [DecidableEq B] (s : Finset (B ⊕ B)) (a b : Finset B) :
    Word.mask s (a.disjSum b) = Word.mask s.toLeft a * Word.mask s.toRight b := by
  by_cases h : s.toLeft ⊆ a <;> by_cases k : s.toRight ⊆ b <;> simp [Word.mask,subset_disjSum,h,k]

theorem actual_expansion {P d : ℕ} (hd : d < 2^P) (x y : Fin (2^P)) :
    Word.chi d ((x.val*y.val)%2^P) = ∑ t ∈ Word.support (gate P d),
      Word.mask t.toLeft (digits (fun _ : Fin 1 => x)) * Word.mask t.toRight (digits (fun _ : Fin 1 => y)) := by
  rw [← actual_inputs hd,Word.expansion (gate P d)]
  exact sum_congr rfl fun t _ => split_mask t _ _

theorem zero_mask (x : ℕ) : Word.chi 0 x = 1 := by simp [Word.chi]

#print axioms actual_inputs
#print axioms computed_matrix
#print axioms computed_rank
#print axioms actual_expansion
#print axioms zero_mask

end Paper7.ExternalPrice.WordProduct
