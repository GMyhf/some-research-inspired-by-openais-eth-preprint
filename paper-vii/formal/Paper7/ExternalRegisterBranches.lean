import Paper7.AlgebraWordANF

/-! A shared finite control selects one complete branch on each tuple of
original register tests. Both the selector and the result may use every
external variable. -/

noncomputable section

namespace Paper7.ExternalPrice.Registers

open MaskRank SignalPrice
open scoped BigOperators

variable {I : Type} [Fintype I] {A : Format I}

/-- The zero output mask selects the unit table, including on an empty
Cartesian test. -/
theorem empty_mask (P : Spectral I) {B : Type} [DecidableEq B]
    (register : Labels A → Finset B) :
    (fun t => Word.mask ∅ (register t)) = (1 : Array A) ∧
    P.value A (fun t => Word.mask ∅ (register t)) ≤ 1 := by
  have same : (fun t => Word.mask ∅ (register t)) = (1 : Array A) := by
    funext t
    simp [Word.mask]
  refine ⟨same,?_⟩
  rw [same]
  exact ones P A

theorem guarded_branches (P : Spectral I) {B : Type} (branches : Finset B)
    (guard result : B → Array A) :
    P.value A (∑ b ∈ branches, guard b * result b) ≤
      ∑ b ∈ branches, P.value A (guard b) * P.value A (result b) :=
  (sum_bound P branches _).trans
    (Finset.sum_le_sum fun b _ => matching P (guard b) (result b))

theorem selected_branches (P : Spectral I) {B : Type} [DecidableEq B] (branches : Finset B)
    (choose : Labels A → B) (valid : ∀ t, choose t ∈ branches) (result : B → Array A) :
    P.value A (fun t => result (choose t) t) ≤
      ∑ b ∈ branches, P.value A (fun t => if choose t = b then 1 else 0) * P.value A (result b) := by
  let guard (b : B) : Array A := fun t => if choose t = b then 1 else 0
  have observable : (fun t => result (choose t) t) = ∑ b ∈ branches, guard b * result b := by
    funext t
    rw [Finset.sum_apply,Finset.sum_eq_single (choose t)]
    · simp [guard]
    · intro b _ different
      simp [guard,Ne.symm different]
    · exact fun absent => (absent (valid t)).elim
  rw [observable]
  exact guarded_branches P branches guard result

#print axioms empty_mask
#print axioms guarded_branches
#print axioms selected_branches

end Paper7.ExternalPrice.Registers
