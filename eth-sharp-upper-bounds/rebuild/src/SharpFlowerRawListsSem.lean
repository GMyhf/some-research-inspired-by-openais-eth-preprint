import SharpFlowerSeededRaw

namespace ETHSharpOuter.SparseDfs.Flower
namespace RawScan

/-- Exact left raw clause membership, before source minimal reduction.
Order and multiplicity are intentionally irrelevant here. -/
theorem left_raw_membership (x : RawScan) (C : Finset (Fin x.n)) :
    C ∈ x.acc false x.rows.length ↔
      C=x.H ∨ C ∈ x.rows ∧ ¬(x.row C).hit := by
  simp only [acc,List.take_length,List.mem_append,List.mem_flatMap,List.mem_reverse,
    Bool.false_eq_true,if_false,List.mem_singleton]
  constructor
  · rintro (⟨D,hD,in_⟩ | hC)
    · by_cases h : (x.row D).hit
      · simp [RawChildRow,h] at in_
      · have e : C=D := by simpa [RawChildRow,h] using in_
        subst D
        exact Or.inr ⟨hD,h⟩
    · exact Or.inl hC
  · rintro (hC | ⟨hC,h⟩)
    · exact Or.inr hC
    · exact Or.inl ⟨C,hC,by simp [RawChildRow,h]⟩

/-- Exact right raw clause membership: retained clauses, selected petals,
and the actual unit-list insertion. -/
theorem right_raw_membership (x : RawScan) (C : Finset (Fin x.n)) :
    C ∈ x.acc true x.rows.length ↔
      (C ∈ x.rows ∧ ¬(x.row C).hit) ∨
      (∃ D∈x.rows,(x.row D).hit ∧ C=D \ x.H) ∨ C∈x.units := by
  simp only [acc,List.take_length,List.mem_append,List.mem_flatMap,List.mem_reverse,if_true]
  constructor
  · rintro (⟨D,hD,in_⟩ | u)
    · by_cases h : (x.row D).hit
      · refine Or.inr (Or.inl ⟨D,hD,h,?_⟩)
        simpa [RawChildRow,h] using in_
      · have e : C=D := by simpa [RawChildRow,h] using in_
        subst D
        exact Or.inl ⟨hD,h⟩
    · exact Or.inr (Or.inr u)
  · rintro (⟨hC,h⟩ | ⟨D,hD,h,e⟩ | u)
    · exact Or.inl ⟨C,hC,by simp [RawChildRow,h]⟩
    · exact Or.inl ⟨D,hD,by simp [RawChildRow,h,e]⟩
    · exact Or.inr u

#print axioms left_raw_membership
#print axioms right_raw_membership
end RawScan
end ETHSharpOuter.SparseDfs.Flower
