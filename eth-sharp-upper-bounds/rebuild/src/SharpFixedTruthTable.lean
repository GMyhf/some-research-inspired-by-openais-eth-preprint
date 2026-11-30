import SharpFixedPortableEnd

namespace SharpETH.Fixed
noncomputable section
open Classical
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Truth tables indexed by bounded finite physical port words. -/
def portTable {d : ℕ} (p : (Fin d → Bool) → Bool) : List Bool :=
  (List.ofFn (fun i : Fin (Fintype.card (Fin d → Bool)) =>
    p ((Fintype.equivFin (Fin d → Bool)).symm i)))

theorem table_length {d : ℕ} (p : (Fin d → Bool) → Bool) :
    (portTable p).length = 2 ^ d := by
  simp [portTable]

def tableAddress {d : ℕ} (b : Fin d → Bool) : Fin (Fintype.card (Fin d → Bool)) :=
  Fintype.equivFin _ b

theorem table_literal {d : ℕ} (p : (Fin d → Bool) → Bool) (b : Fin d → Bool) :
    (portTable p)[(tableAddress b).val]'(by simpa only [portTable,List.length_ofFn]
      using (tableAddress b).isLt) = p b := by
  simp [portTable,tableAddress]

/-- A clause treats both signs separately when they occur on one physical port. -/
def clauseEntry (signs : List (Fin d × Bool)) (b : Fin d → Bool) : Bool :=
  signs.any (fun z => b z.1 == z.2)

def equalityEntry (b : Fin d → Bool) : Bool := decide (∃ x, ∀ i, b i = x)
def fixedEntry (b : Fin 1 → Bool) : Bool := !b 0
def freeEntry (_ : Fin 1 → Bool) : Bool := true

theorem clause_entry_iff (signs : List (Fin d × Bool)) (b : Fin d → Bool) :
    clauseEntry signs b = true ↔ ∃ z ∈ signs, b z.1 = z.2 := by
  simp [clauseEntry]

theorem equality_entry_iff (b : Fin d → Bool) :
    equalityEntry b = true ↔ ∃ x, ∀ i, b i = x := by simp [equalityEntry]

theorem padded_false_local (b : Fin 1 → Bool) :
    fixedEntry b = true ∧ freeEntry b = true ↔ b 0 = false := by
  cases h : b 0 <;> simp [fixedEntry,freeEntry,h]

structure LocalTable where
  d : ℕ
  pred : (Fin d → Bool) → Bool

def leftEntries (D : LocalTable) : List Bool := portTable D.pred

theorem all_table_cells_bounded {N B : ℕ} (ds : Fin N → LocalTable)
    (h : ∀ j, (ds j).d ≤ B) :
    (∑ j : Fin N, (leftEntries (ds j)).length) ≤ N * 2 ^ B := by
  calc
    (∑ j : Fin N, (leftEntries (ds j)).length) ≤ ∑ _j : Fin N, 2^B := by
      apply Finset.sum_le_sum
      intro j _
      rw [leftEntries,table_length]
      exact Nat.pow_le_pow_right (by decide) (h j)
    _ = N * 2 ^ B := by simp

/-- Every chain vertex is addressed by its variable and actual row index. -/
def eqRows (F : Formula V) (v : V) :=
  chainScopes (externalList F v) (internalList F v)

abbrev LeftVertex (F : Formula V) :=
  F ⊕ ((Σ v : V, Fin (eqRows F v).length) ⊕ Fin (Fintype.card V))
abbrev RightVertex (F : Formula V) := Wire F ⊕ Fin (Fintype.card V)

def leftAccept (F : Formula V) (x : PaddedWire F → Bool) : LeftVertex F → Prop
  | .inl C =>
    ∃ (l : V × Bool) (h : l ∈ C.val), x (.inl (literalPort (C:=C) l h,false)) = l.2
  | .inr (.inl ⟨v,j⟩) =>
    ∃ b, constantOn (fun e=>x (.inl (e,false))) (eqRows F v)[j.val] b
  | .inr (.inr j) => x (.inr j) = false

def rightAccept (F : Formula V) (x : PaddedWire F → Bool) : RightVertex F → Prop
  | .inl e => x (.inl (e,false)) = x (.inl (e,true))
  | .inr _ => True

theorem physical_vertex_factorization (F : Formula V) (x : PaddedWire F → Bool) :
    paddedOK F x ↔ (∀ v, leftAccept F x v) ∧ (∀ v, rightAccept F x v) := by
  constructor
  · rintro ⟨pad,split,g,clauses⟩
    constructor
    · rintro (C|⟨v,j⟩|j)
      · exact clauses C
      · exact g v _ (List.getElem_mem j.isLt)
      · exact pad j
    · rintro (e|j)
      · exact split e
      · trivial
  · rintro ⟨left,right⟩
    refine ⟨fun j=>left (.inr (.inr j)),fun e=>right (.inl e),?_,fun C=>left (.inl C)⟩
    intro v row hr
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hr
    rw [←he]
    exact left (.inr (.inl ⟨v,⟨j,hj⟩⟩))
#print axioms table_length
#print axioms table_literal
#print axioms clause_entry_iff
#print axioms equality_entry_iff
#print axioms padded_false_local
#print axioms all_table_cells_bounded
#print axioms physical_vertex_factorization
end
end SharpETH.Fixed

