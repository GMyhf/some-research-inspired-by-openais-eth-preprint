import Paper7.DNNFOriginalSparseReads

/-! Construct all original-bag truth tables and their canonical coordinates
from raw name occurrences. Public wiring needs only the parsed list lengths,
the tree syntax and the bag capacity; no distinct coordinate lists occur
among the inputs. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile OrdinaryFile.Writer BitStream WordSimulation BitRows DefinitionalCNF OrdinarySource
variable {I : Type} {a : ℕ}

def bagWords : (s : Shape α) → Site s → List α
  | .bag xs,_ => xs
  | .attach p _,.inl j => bagWords p j
  | .attach _ q,.inr j => bagWords q j

theorem bag_words (v : I→Bool) (s : Shape (BitRows.Name I a)) (i : Site s) :
    (actualTree v s).atBag (siteOf v s i) = ((bagWords s i).map (keyValue v)).toFinset := by
  induction s with
  | bag => rfl
  | attach p q hp hq => cases i with | inl i => exact hp i | inr i => exact hq i

theorem bag_len (s : Shape α) (i : Site s) : (bagWords s i).length≤(occurrences s).length := by
  induction s with
  | bag => exact le_rfl
  | attach p q hp hq =>
    cases i with
    | inl i => exact (hp i).trans (by simp [occurrences])
    | inr i => exact (hq i).trans (by simp [occurrences])

theorem bank_len (v : I→Bool) (w : ℕ) (s : Shape (BitRows.Name I a)) (hw : (actualTree v s).bounded w)
    (i : Site s) : (words v (bagWords s i)).length≤w := by
  induction s with
  | bag raw =>
    change (sort (order a) (raw.map (keyValue v))).length≤w
    rw [sort_listing,Coordinates.list_length]
    exact hw
  | attach p q hp hq => cases i with | inl i => exact hp hw.1 i | inr i => exact hq hw.2 i

def clauseBits (w : ℕ) (r : Fin (2^w)) : List (Signed I a) → Block (I ⊕ Bank a w) Unit
  | [] => .constant false
  | l::ls => Block.combine (· || ·)
    (Block.combine (· == ·) (gather w r l.key) (.input (.inl l.polarity))) (clauseBits w r ls)

theorem clauseBits_value (v : I→Bool) (w : ℕ) (r : Fin (2^w)) (xs : List (BitVec a)) (ls : List (Signed I a)) :
    (clauseBits w r ls).run (Sum.elim v (wordBank w xs)) () =
      clauseValue (rankedValue w xs r) (ls.map (actual v)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [clauseBits,Block.run_combine,gather_value,Block.run_input,Sum.elim_inl,ih,
      List.map_cons,clauseValue,List.any_cons,literalValue,actual]
    cases rankedValue w xs r (keyValue v l.key) <;> cases v l.polarity <;> rfl

theorem clauseBits_cost (w : ℕ) (r : Fin (2^w)) (ls : List (Signed I a)) :
    (clauseBits w r ls).gates ≤ ls.length*(w*(2*a+3)+3)+1 := by
  induction ls with
  | nil => simp [clauseBits,Block.gates]
  | cons l ls ih =>
    have H := gather_cost w r l.key
    simp only [clauseBits,Block.gates_combine,Block.gates_input,add_zero,List.length_cons,Nat.succ_mul ls.length]
    omega

def gateRow (w : ℕ) (r : Fin (2^w)) (s : Shape (BitRows.Name I a)) (i : Site s) :
    List (List (Signed I a)) → Block (I ⊕ Bank a w) Unit
  | [] => .constant true
  | l::ls => Block.combine (· && ·) (Block.combine (fun active value => !active || value)
      ((path l s i).reindex Sum.inl) (clauseBits w r l)) (gateRow w r s i ls)

theorem gateRow_value (v : I→Bool) (w : ℕ) (r : Fin (2^w)) (s : Shape (BitRows.Name I a)) (i : Site s)
    (f : List (List (Signed I a))) (xs : List (BitVec a)) :
    (gateRow w r s i f).run (Sum.elim v (wordBank w xs)) () = true ↔
      ∀ l∈f, (actualTree v s).locate (clauseVars (l.map (actual v))) = siteOf v s i →
        clauseValue (rankedValue w xs r) (l.map (actual v)) = true := by
  induction f with
  | nil => simp [gateRow,Block.run]
  | cons l ls ih =>
    simp only [gateRow,Block.run_combine,clauseBits_value,Bool.and_eq_true,ih,
      List.mem_cons,forall_eq_or_imp]
    change ((!(path l s i).run v () || _) = true ∧ _) ↔ _
    rw [←path_correct v l s i]
    cases (path l s i).run v () <;> simp

def tablePrice (a w S h c K : ℕ) := 1+c*(4+2*h)+K*(w*(2*a+3)+3+h*(S*(2*a+2)+2))

theorem gateRow_cost (w : ℕ) (r : Fin (2^w)) (s : Shape (BitRows.Name I a)) (i : Site s) (f : List (List (Signed I a))) :
    (gateRow w r s i f).gates ≤ tablePrice a w (occurrences s).length (height s) f.length (literals f) := by
  induction f with
  | nil => simp [gateRow,tablePrice,literals,Block.gates]
  | cons l ls ih =>
    have P := path_cost l s i
    have C := clauseBits_cost w r l
    simp only [gateRow,Block.gates_combine,Block.gates_reindex]
    apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add P C) 1) ih) 1).trans
    have L : literals (l::ls) = l.length+literals ls := rfl
    rw [List.length_cons,L]
    unfold tablePrice
    apply le_of_eq
    ring

def siteTable (w : ℕ) (s : Shape (BitRows.Name I a)) (i : Site s) (f : List (List (Signed I a))) :=
  (rawBank w (bagWords s i)).thread (Block.vector (2^w) (fun r => gateRow w r s i f))

def tables (w : ℕ) (s : Shape (BitRows.Name I a)) (f : List (List (Signed I a))) :=
  bundle s (fun _ => Fin (2^w)) (fun i => siteTable w s i f)

theorem tables_row (v : I→Bool) (w : ℕ) (r : Fin (2^w)) (s : Shape (BitRows.Name I a)) (i : Site s)
    (f : List (List (Signed I a))) :
    (tables w s f).run v ⟨i,r⟩ = true ↔
      ∀ l∈f, (actualTree v s).locate (clauseVars (l.map (actual v))) = siteOf v s i →
        clauseValue (rankedValue w (words v (bagWords s i)) r) (l.map (actual v))=true := by
  simp only [tables,bundle_run,siteTable,Block.run_thread,rawBank_value,Block.run_vector,gateRow_value]

theorem tables_cost (w : ℕ) (s : Shape (BitRows.Name I a)) (f : List (List (Signed I a))) :
    (tables w s f).gates ≤ leaves s*(1+(occurrences s).length*(1+w*(23*a+8)) +
      2^w*tablePrice a w (occurrences s).length (height s) f.length (literals f)) := by
  apply bundle_cost
  intro i
  rw [siteTable,Block.gates_thread,Block.gates_vector]
  apply Nat.add_le_add
  · apply (rawBank_cost w (bagWords s i)).trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (bag_len s i)) _
  · calc
      _ ≤ ∑ _r : Fin (2^w), tablePrice a w (occurrences s).length (height s) f.length (literals f) :=
        Finset.sum_le_sum (fun r _ => gateRow_cost w r s i f)
      _ = _ := by simp

theorem tables_source (v : I→Bool) (w : ℕ) (s : Shape (BitRows.Name I a)) (f : List (List (Signed I a)))
    (z : BitVec a→Bool) (conn : (actualTree v s).connected) (primal : (actualTree v s).primal (f.map (List.map (actual v))))
    (width : (actualTree v s).bounded w) :
    (∀ i,(tables w s f).run v ⟨i,globalIndex w (words v (bagWords s i)) z⟩=true) ↔
      Holds (f.map (List.map (actual v))) z := by
  have agree (i : Site s) (l : List (Signed I a)) (hl : l∈f)
      (owner : (actualTree v s).locate (clauseVars (l.map (actual v))) = siteOf v s i) :
      clauseValue (rankedValue w (words v (bagWords s i)) (globalIndex w (words v (bagWords s i)) z)) (l.map (actual v)) =
        clauseValue z (l.map (actual v)) := by
    have contained := Tree.locate_contains (actualTree v s) _ conn (primal _ (List.mem_map_of_mem hl))
    rw [owner,bag_words] at contained
    apply Bool.eq_iff_iff.mpr
    simp only [clauseValue,List.any_map,List.any_eq_true]
    apply exists_congr
    intro lit
    apply and_congr_right
    intro mem
    have member : keyValue v lit.key ∈ clauseVars (l.map (actual v)) :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨actual v lit,List.mem_map_of_mem mem,rfl⟩)
    have hit : keyValue v lit.key ∈ words v (bagWords s i) :=
      (sort_member _ _ _).mpr (List.mem_toFinset.mp (contained member))
    simp [literalValue,actual,gather_global w _ z (bank_len v w s width i) _ hit]
  simp only [tables_row]
  constructor
  · intro rows clause inF
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inF
    obtain ⟨i,hi⟩ := all_sites v s ((actualTree v s).locate (clauseVars (l.map (actual v))))
    rw [←agree i l hl hi.symm]
    exact rows _ l hl hi.symm
  · intro holds i l hl owner
    rw [agree i l hl owner]
    exact holds _ (List.mem_map_of_mem hl)

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.tables_source
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.tables_cost
