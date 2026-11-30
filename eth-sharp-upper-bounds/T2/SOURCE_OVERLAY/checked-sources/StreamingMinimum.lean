import ExactQuerySelection

namespace ETHSharpOuter.Greedy

/-- Bounded-memory transition for the greedy minimum: retain just the
earlier of two equal scores. -/
def updateBest {R : Type*} (score : R → ℕ) (best trial : R) : R :=
  if score best ≤ score trial then best else trial

theorem updateBest_assoc {R : Type*} (score : R → ℕ) (a b c : R) :
    updateBest score (updateBest score a b) c = updateBest score a (updateBest score b c) := by
  unfold updateBest
  by_cases h₁ : score a ≤ score b <;> by_cases h₂ : score b ≤ score c <;>
    by_cases h₃ : score a ≤ score c <;> simp [h₁,h₂,h₃] <;> omega

theorem firstMin_streaming {R : Type*} (score : R → ℕ) (head : R) (rows : List R) :
    rows.foldl (updateBest score) head = firstMin score head rows := by
  induction rows generalizing head with
  | nil => rfl
  | cons next rest ih =>
    rw [List.foldl_cons, ih (updateBest score head next)]
    change firstMin score (updateBest score head next) rest =
      updateBest score head (firstMin score next rest)
    cases rest with
    | nil => rfl
    | cons a tail =>
      show updateBest score (updateBest score head next) (firstMin score a tail) =
        updateBest score head (updateBest score next (firstMin score a tail))
      exact updateBest_assoc score head next _

#print axioms updateBest_assoc
#print axioms firstMin_streaming
end ETHSharpOuter.Greedy

