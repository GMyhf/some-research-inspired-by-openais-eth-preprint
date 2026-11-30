import IndexedOccurrence

namespace CP131.PeakTrace

/-- Output witnesses are supplied per gate identity, before forgetting which
gate had that exponent. Two different gates may share an exponent. -/
def liveExponents {G X : Type} (gates : List G) (exp : G → Nat)
    (Live : G → X → Prop) [DecidablePred (fun g => ∃ x, Live g x)] : List Nat :=
  (gates.filter (fun g => decide (∃ x, Live g x))).map exp

theorem liveOccurrence {J G X : Type} (all : List J) (gates : J → List G)
    (exp : G → Nat) (Live : G → X → Prop)
    [DecidablePred (fun g => ∃ x, Live g x)]
    (depth : J → Nat) (T : Nat) (positive : 0<T)
    (h : ∃ j : J, ∃ a ∈ List.replicate (depth j)
      (indexedPeak all (fun j => liveExponents (gates j) exp Live)), 2^T≤a+1) :
    ∃ j ∈ all, ∃ g ∈ gates j, ∃ x, Live g x ∧ 2^T≤exp g+1 := by
  obtain ⟨j,hj,b,hb,size⟩ := indexed_actual all _ depth T positive h
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hb
  have proof := List.mem_filter.mp hg
  obtain ⟨x,hx⟩ := of_decide_eq_true proof.2
  exact ⟨j,hj,g,proof.1,x,hx,size⟩

/-- A local counterexample to deducing a nonzero numerator from (ordinary
integer) divisibility, even once the actual exponent is known. -/
theorem zero_numerator (b : Nat) : 2^b ∣ (0 : Nat) ∧ 0 / 2^b = 0 := by
  exact ⟨⟨0, (Nat.mul_zero _).symm⟩, Nat.zero_div _⟩

end CP131.PeakTrace
#print axioms CP131.PeakTrace.liveOccurrence
#print axioms CP131.PeakTrace.zero_numerator
