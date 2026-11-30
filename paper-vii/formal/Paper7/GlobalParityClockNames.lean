import Paper7.GlobalParityArcSchedule

/-! Numerical declaration names change only the input loads. The exact
ripple, overflow and comparison instructions retain both original
predecessors under the public naming of edges and clock bits. -/
namespace Paper7.GlobalParityClockNames
open GlobalParityTruthRecords GlobalParityClockRecords
theorem load_ (f:I→J) (a:Fin k→I):(loads k a).map (mapped f)=loads k (f∘a):=by
  induction k with
  | zero=>rfl
  | succ n ih=>rw [loads,List.map_append,ih,loads];rfl
theorem add_ (f:I→J) (b:Fin k→ℕ):(increments (I:=I) k b).map (mapped f)=increments (I:=J) k b:=by
  induction k with
  | zero=>rfl
  | succ n ih=>rw [increments,List.map_append,ih,increments];rfl
theorem check_ (f:I→J) (b:Fin k→ℕ) (a:Fin k→I) (j:ℕ):
    (comparisons k b a j).map (mapped f)=comparisons k b (f∘a) j:=by
  induction k generalizing j with
  | zero=>rfl
  | succ n ih=>rw [comparisons,List.map_append,ih,comparisons];rfl
theorem clock_ (f:I→J) (a b:Fin k→I):
    (clock k a b).map (mapped f)=clock k (f∘a) (f∘b):=by
  unfold clock;rw [List.map_append,List.map_append,List.map_append,load_,add_,check_];rfl
#print axioms clock_
end Paper7.GlobalParityClockNames

