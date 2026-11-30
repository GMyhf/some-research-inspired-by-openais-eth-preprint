import LabeledClause
import SharpFixedRowKinds

namespace SharpETH.Fixed.Concrete
variable {n : ℕ}

/-- Literal polarity is paired with its physical variable slot. Each clause
can contain both polarities at the same slot. -/
def ordinalLiterals (C : Clause (Fin n)) (lits : List (Fin n × Bool)) : List (ℕ × Bool) :=
  lits.map (fun l=>((variableOrder C).idxOf l.1,l.2))

def ordinalBits (C : Clause (Fin n)) (a : Fin n → Bool) : List Bool :=
  (variableOrder C).map a

theorem literal_slot (C : Clause (Fin n)) (a : Fin n → Bool) (l : Fin n × Bool)
    (h : l∈C) :
    (ordinalBits C a)[(variableOrder C).idxOf l.1]? = some (a l.1) := by
  have hm : l.1∈variableOrder C :=
    (mem_variableOrder ..).mpr (Finset.mem_image.mpr ⟨l,h,rfl⟩)
  have hi := List.idxOf_lt_length_iff.mpr hm
  have hx := List.idxOf_get (a:=l.1) (l:=variableOrder C) hi
  unfold ordinalBits
  rw [List.getElem?_map,List.getElem?_eq_getElem hi]
  simpa only [List.get_eq_getElem,Option.map_some] using congrArg (fun j=>some (a j)) hx

theorem ordinal_eval_eq (C : Clause (Fin n)) (lits : List (Fin n × Bool))
    (exactLits : ∀ l, l∈lits ↔ l∈C) (a : Fin n → Bool) :
    Incidence.rowEval (.signed (ordinalLiterals C lits)) (ordinalBits C a)=true ↔
      ∃ l∈C, a l.1=l.2 := by
  rw [Incidence.signed_row_iff]
  constructor
  · rintro ⟨z,h,he⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
    have ht := (exactLits l).mp hl
    have he' : some (a l.1)=some l.2 := (literal_slot C a l ht).symm.trans he
    exact ⟨l,ht,Option.some.inj he'⟩
  · rintro ⟨l,hl,he⟩
    exact ⟨_,List.mem_map.mpr ⟨l,(exactLits l).mpr hl,rfl⟩,
      (literal_slot C a l hl).trans (congrArg some he)⟩

#print axioms literal_slot
#print axioms ordinal_eval_eq
end SharpETH.Fixed.Concrete
