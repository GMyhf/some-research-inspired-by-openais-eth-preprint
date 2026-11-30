import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

/-! A portable counting consequence of prefix head containment. This does not
prove a microstep trace or substitute for the official visited-space bridge. -/
namespace SharpETH.Fixed.FinalQA
open scoped BigOperators

def prefixCells {k : Nat} (head : Nat → Fin k → Int) (steps : Nat) (i : Fin k) :
    Finset Int :=
  (Finset.range (steps+1)).image (fun t => head t i)

theorem prefixCells_card_le {k : Nat} (head : Nat → Fin k → Int) (steps W : Nat)
    (bound : ∀ t ≤ steps, ∀ i, -(W : Int) ≤ head t i ∧ head t i ≤ (W : Int))
    (i : Fin k) :
    (prefixCells head steps i).card ≤ 2*W+1 := by
  have subset : prefixCells head steps i ⊆ Finset.Icc (-(W : Int)) (W : Int) := by
    intro z h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_Icc.mpr (bound t (Nat.le_of_lt_succ (Finset.mem_range.mp ht)) i)
  have h := Finset.card_le_card subset
  rw [Int.card_Icc] at h
  have hnorm : ((W : Int)+1- (-(W : Int))).toNat = 2*W+1 := by omega
  rwa [hnorm] at h

theorem prefixCells_sum_card_le {k : Nat} (head : Nat → Fin k → Int) (steps W : Nat)
    (bound : ∀ t ≤ steps, ∀ i, -(W : Int) ≤ head t i ∧ head t i ≤ (W : Int)) :
    (∑ i, (prefixCells head steps i).card) ≤ k*(2*W+1) := by
  calc
    _ ≤ ∑ _ : Fin k, (2*W+1) := Finset.sum_le_sum fun i _ =>
      prefixCells_card_le head steps W bound i
    _ = _ := by simp

#print axioms prefixCells_card_le
#print axioms prefixCells_sum_card_le
end SharpETH.Fixed.FinalQA
