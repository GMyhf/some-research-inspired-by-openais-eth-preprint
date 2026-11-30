import BinaryGreedyFull

namespace ETHSharpOuter.Greedy

theorem firstMin_offset_independent {R : Type*}
    (score : R → ℕ) (const_ : ℕ) (head : R) (rows : List R) :
    firstMin (fun r => const_+score r) head rows = firstMin score head rows := by
  induction rows generalizing head with
  | nil => rfl
  | cons next rest ih =>
    simp only [firstMin, ih next, Nat.add_le_add_iff_left]

/-- A caller supplies its exact common-zero callback values, not SATcount;
the latter is only an invariant witnessing a common semantic offset. -/
theorem exact_query_selection {R : Type*}
    (query bad : R → ℕ) (SATcount : ℕ) (head : R) (rows : List R)
    (exact_callback : ∀ r : R, query r = SATcount + bad r) :
    firstMin query head rows = firstMin bad head rows := by
  rw [show query = (fun r => SATcount+bad r) by exact funext exact_callback]
  exact firstMin_offset_independent bad SATcount head rows

#print axioms firstMin_offset_independent
#print axioms exact_query_selection
end ETHSharpOuter.Greedy
