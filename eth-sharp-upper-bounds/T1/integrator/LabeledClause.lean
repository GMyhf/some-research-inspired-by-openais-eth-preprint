import OrderedPorts

namespace SharpETH.Fixed

variable {n : ℕ}

/-- Actual numbered ports use variable order, independent of the order of
the literals and of the polarity. -/
def variableOrder (C : Clause (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (v ∈ scope C))

def labeledPortBits (C : Clause (Fin n)) (a : Fin n → Bool) : List (Fin n × Bool) :=
  (variableOrder C).map (fun v => (v,a v))

/-- Table row consumes bits keyed to the port order, not a zip with the
literal list. Two opposite literals for one variable share the same key. -/
def evalLabeledClause (lits ports : List (Fin n × Bool)) : Bool :=
  lits.any (fun l => ports.any (fun p => decide (l = p)))

theorem mem_labeledPortBits (C : Clause (Fin n)) (a : Fin n → Bool) (l : Fin n × Bool) :
    l ∈ labeledPortBits C a ↔ l.1 ∈ scope C ∧ l.2 = a l.1 := by
  simp only [labeledPortBits,List.mem_map,variableOrder,List.mem_filter,List.mem_finRange,
    true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨v,h,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,he⟩
    exact ⟨l.1,h,Prod.ext rfl he.symm⟩

theorem evalLabeledClause_eq_true (C : Clause (Fin n)) (lits : List (Fin n × Bool))
    (exactLits : ∀ l, l ∈ lits ↔ l ∈ C) (a : Fin n → Bool) :
    evalLabeledClause lits (labeledPortBits C a) = true ↔
      ∃ l ∈ C, a l.1 = l.2 := by
  simp only [evalLabeledClause,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨l,h, p,hp,rfl⟩
    exact ⟨l,(exactLits _).mp h,((mem_labeledPortBits C a l).mp hp).2.symm⟩
  · rintro ⟨l,h,he⟩
    have p : l.1 ∈ scope C := by exact Finset.mem_image.mpr ⟨l,h,rfl⟩
    exact ⟨l,(exactLits _).mpr h,l,(mem_labeledPortBits C a l).mpr ⟨p,he.symm⟩,rfl⟩

theorem mem_variableOrder (C : Clause (Fin n)) (v : Fin n) :
    v ∈ variableOrder C ↔ v ∈ scope C := by simp [variableOrder]

theorem variableOrder_nodup (C : Clause (Fin n)) : (variableOrder C).Nodup :=
  (List.nodup_finRange n).filter _

theorem variableOrder_length (C : Clause (Fin n)) : (variableOrder C).length = (scope C).card := by
  classical
  rw [← List.toFinset_card_of_nodup (variableOrder_nodup C)]
  congr 1
  ext v
  simp [mem_variableOrder]

#print axioms mem_labeledPortBits
#print axioms evalLabeledClause_eq_true
#print axioms mem_variableOrder
#print axioms variableOrder_nodup
#print axioms variableOrder_length
end SharpETH.Fixed
