import Occurrence

namespace CP131.PeakTrace

/-- Index-preserving flattening of a finite ordered record enumeration. Each
record's event list contains only quotients in its chosen fixed programs. -/
def indexedEvents {J : Type} (all : List J) (events : J → List Nat) : List Nat :=
  (all.map events).flatten

def indexedPeak {J : Type} (all : List J) (events : J → List Nat) : Nat :=
  maximum (indexedEvents all events)

theorem indexed_le_peak {J : Type} (all : List J) (events : J → List Nat)
    (j : J) (hj : j ∈ all) (b : Nat) (hb : b ∈ events j) :
    b ≤ indexedPeak all events :=
  le_maximum b _ (List.mem_flatten.mpr ⟨events j, List.mem_map.mpr ⟨j,hj,rfl⟩,hb⟩)

theorem indexed_actual {J : Type} (all : List J) (events : J → List Nat)
    (depth : J → Nat) (T : Nat) (pos : 0 < T)
    (large : ∃ j : J, ∃ a ∈ List.replicate (depth j) (indexedPeak all events), 2^T ≤ a+1) :
    ∃ j ∈ all, ∃ b ∈ events j, 2^T ≤ b+1 := by
  obtain ⟨j,a,ha,h⟩ := large
  have aa : a = indexedPeak all events := List.eq_of_mem_replicate ha
  have h' : 2^T ≤ indexedPeak all events+1 := aa ▸ h
  have two : 2 ≤ (2:Nat)^T := by
    cases T with
    | zero => omega
    | succ t =>
      rw [Nat.pow_succ]
      have := Nat.pow_pos (a := 2) (n := t) (by decide)
      omega
  have mem : indexedPeak all events ∈ indexedEvents all events :=
    maximum_mem (indexedEvents all events) (Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_trans two h')))
  obtain ⟨l,hl,hb⟩ := List.mem_flatten.mp mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  exact ⟨j,hj,indexedPeak all events,hb,h'⟩

/-- An event realization certificate identifies each named syntactic event
with an operation on some genuine run. The expensive event and its
execution share the same record index and integer exponent. -/
theorem realized_actual {J X : Type} (all : List J) (events : J → List Nat)
    (depth : J → Nat) (T : Nat) (pos : 0 < T)
    (large : ∃ j : J, ∃ a ∈ List.replicate (depth j) (indexedPeak all events), 2^T ≤ a+1)
    (Uses : X → J → Nat → Prop)
    (realize : ∀ j ∈ all, ∀ b ∈ events j, ∃ x, Uses x j b) :
    ∃ x j b, Uses x j b ∧ 2^T ≤ b+1 := by
  obtain ⟨j,hj,b,hb,size⟩ := indexed_actual all events depth T pos large
  obtain ⟨x,uses⟩ := realize j hj b hb
  exact ⟨x,j,b,uses,size⟩

end CP131.PeakTrace

#print axioms CP131.PeakTrace.indexed_le_peak
#print axioms CP131.PeakTrace.indexed_actual

#print axioms CP131.PeakTrace.realized_actual
