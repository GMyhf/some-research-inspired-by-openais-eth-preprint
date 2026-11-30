import Paper7.DNNFOriginalBitPreparation

/-! Assemble all routed and evaluated original-bag tables as one bounded
fan-in circuit. The prepared conjunction on the rows selected by a global
assignment is exactly the input CNF. -/
namespace Paper7.DNNF.OrdinaryTree.BitRows
open WordSimulation WordSimulation.Arithmetic DefinitionalCNF OrdinarySource

def leaves : Shape α → ℕ
  | .bag _ => 1
  | .attach p q => leaves p + leaves q

def bundle {I : Type} : (s : Shape α) → (O : Site s → Type) →
    ((i : Site s) → Block I (O i)) → Block I ((i : Site s) × O i)
  | .bag _,_,f => (f ()).project (fun z => z.2)
  | .attach p q,O,f =>
    (Block.fork (bundle p (fun i => O (.inl i)) (fun i => f (.inl i)))
      (bundle q (fun i => O (.inr i)) (fun i => f (.inr i)))).project
      (fun ⟨site,idx⟩ => match site with | .inl i => .inl ⟨i,idx⟩ | .inr j => .inr ⟨j,idx⟩)

theorem bundle_run {I : Type} (s : Shape α) (O : Site s → Type) (f : (i : Site s) → Block I (O i))
    (v : I → Bool) (i : Site s) (o : O i) :
    (bundle s O f).run v ⟨i,o⟩ = (f i).run v o := by
  induction s with
  | bag => cases i; rfl
  | attach p q hp hq =>
    cases i with
    | inl i => exact hp (fun u => O (.inl u)) (fun u => f (.inl u)) i o
    | inr j => exact hq (fun u => O (.inr u)) (fun u => f (.inr u)) j o

theorem bundle_cost {I : Type} (s : Shape α) (O : Site s → Type) (f : (i : Site s) → Block I (O i))
    (price : ℕ) (limit : ∀ i,(f i).gates≤price) : (bundle s O f).gates ≤ leaves s*price := by
  induction s with
  | bag => simpa [bundle,leaves] using limit ()
  | attach p q hp hq =>
    simp only [bundle,Block.gates_project,Block.gates,leaves,Nat.add_mul]
    exact Nat.add_le_add (hp _ _ (fun i => limit (.inl i))) (hq _ _ (fun i => limit (.inr i)))

theorem all_sites {I : Type} {a : ℕ} (v : I→Bool) (s : Shape (Name I a)) :
    Function.Surjective (siteOf v s) := by
  induction s with
  | bag => intro i; cases i; exact ⟨(),rfl⟩
  | attach p q hp hq =>
    intro i
    cases i with
    | inl j => obtain ⟨u,rfl⟩ := hp j; exact ⟨.inl u,rfl⟩
    | inr j => obtain ⟨u,rfl⟩ := hq j; exact ⟨.inr u,rfl⟩

def allPrepared {I : Type} {a : ℕ} (s : Shape (Name I a)) (d : Site s → ℕ)
    (keys : (i : Site s) → Fin (d i) → Name I a) (f : List (List (Signed I a))) :=
  bundle s (fun i => Fin (2^(d i))) (fun i => prepared (keys i) s i f)

def selected {I : Type} {a d : ℕ} (v : I→Bool) (keys : Fin d→Name I a) (z : BitVec a→Bool) :
    Fin (2^d) := (bitWord (fun i => z (keyValue v (keys i)))).toFin

theorem selected_bit {I : Type} {a d : ℕ} (v : I→Bool) (keys : Fin d→Name I a) (z : BitVec a→Bool)
    (j : Fin d) : (selected v keys z).val.testBit j.val = z (keyValue v (keys j)) :=
  bitWord_digit _ j

theorem allPrepared_source {I : Type} {a : ℕ} (v : I→Bool) (s : Shape (Name I a))
    (d : Site s → ℕ) (keys : (i : Site s) → Fin (d i) → Name I a)
    (f : List (List (Signed I a))) (z : BitVec a→Bool)
    (conn : (actualTree v s).connected) (primal : (actualTree v s).primal (f.map (List.map (actual v))))
    (unique : ∀ i, Function.Injective (fun j => keyValue v (keys i j)))
    (named : ∀ i x, x ∈ (actualTree v s).atBag (siteOf v s i) → ∃ j,keyValue v (keys i j)=x) :
    (∀ i,(allPrepared s d keys f).run v ⟨i,selected v (keys i) z⟩ = true) ↔
      Holds (f.map (List.map (actual v))) z := by
  have localTruth (i : Site s) (l : List (Signed I a)) (hl : l∈f)
      (owns : (actualTree v s).locate (clauseVars (l.map (actual v))) = siteOf v s i) :
      clauseValue (indexedValue v (keys i) (selected v (keys i) z)) (l.map (actual v)) =
        clauseValue z (l.map (actual v)) := by
    have incl := Tree.locate_contains (actualTree v s) _ conn (primal _ (List.mem_map_of_mem hl))
    rw [owns] at incl
    apply Bool.eq_iff_iff.mpr
    simp only [clauseValue,List.any_map,List.any_eq_true]
    apply exists_congr
    intro lit
    apply and_congr_right
    intro occurs
    have mem : keyValue v lit.key ∈ clauseVars (l.map (actual v)) :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨actual v lit,List.mem_map_of_mem occurs,rfl⟩)
    obtain ⟨j,eq⟩ := named i _ (incl mem)
    simp only [Function.comp_apply,literalValue,actual,←eq,indexed_agrees v _ _ (unique i),selected_bit]
  simp only [allPrepared,bundle_run,prepared_correct]
  constructor
  · intro ok clause member
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp member
    obtain ⟨i,hi⟩ := all_sites v s ((actualTree v s).locate (clauseVars (l.map (actual v))))
    rw [←localTruth i l hl hi.symm]
    exact ok _ l hl hi.symm
  · intro ok i l hl owns
    rw [localTruth _ _ hl owns]
    exact ok _ (List.mem_map_of_mem hl)

theorem allPrepared_cost {I : Type} {a : ℕ} (s : Shape (Name I a)) (d : Site s → ℕ)
    (keys : (i : Site s) → Fin (d i) → Name I a) (f : List (List (Signed I a)))
    (w : ℕ) (bounded : ∀ i,d i≤w) :
    (allPrepared s d keys f).gates ≤
      leaves s * preparationPrice a w (occurrences s).length (height s) f.length (literals f) := by
  apply bundle_cost
  intro i
  apply (prepared_cost (keys i) s i f).trans
  unfold preparationPrice rowPrice
  gcongr <;> first | exact bounded i | decide

end Paper7.DNNF.OrdinaryTree.BitRows
#print axioms Paper7.DNNF.OrdinaryTree.BitRows.allPrepared_source
#print axioms Paper7.DNNF.OrdinaryTree.BitRows.allPrepared_cost
