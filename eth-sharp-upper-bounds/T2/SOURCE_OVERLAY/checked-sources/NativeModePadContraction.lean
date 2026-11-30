import NeutralWidthPadding
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open scoped BigOperators

def physicalSplit (E P : Nat) :
    (Fin (E+P)→Bool) ≃ (Fin E→Bool) × (Fin P→Bool) where
  toFun b := (fun i=>b (Fin.castAdd P i),fun i=>b (Fin.natAdd E i))
  invFun b := Fin.addCases b.1 b.2
  left_inv b := by
    funext i
    refine Fin.addCases (fun _=>?_) (fun _=>?_) i
    · simp only [Fin.addCases_left]
    · simp only [Fin.addCases_right]
  right_inv b := by
    ext i <;> simp only [Fin.addCases_left,Fin.addCases_right]

/-- Padding affects physical width but not the contraction, with both
old and new port values from the very same Boolean assignment. -/
theorem appended_physical_contraction {R : Type} [CommSemiring R] (E P : Nat)
    (f : (Fin E→Bool)→R) :
    (∑ b : Fin (E+P)→Bool,
      f (fun i=>b (Fin.castAdd P i))*factor (fun i=>b (Fin.natAdd E i))) =
    ∑ a : Fin E→Bool,f a := by
  calc
    _ = ∑ z : (Fin E→Bool) × (Fin P→Bool),f z.1*factor z.2 := by
      exact Fintype.sum_equiv (physicalSplit E P) _ _ (fun _=>rfl)
    _ = _ := contraction_unchanged f

#print axioms physicalSplit
#print axioms appended_physical_contraction
end SharpETH.Compact.NeutralPadding
