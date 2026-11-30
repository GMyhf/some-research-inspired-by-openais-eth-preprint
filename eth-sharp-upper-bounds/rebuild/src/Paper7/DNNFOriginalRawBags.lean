import Paper7.DNNFOriginalRawNames

/-! The rows of an ordinary typed bag are produced by the actual raw-CNF
circuit. Every padding bit is irrelevant to this circuit, so that its raw
table agrees at all indices with the typed bag emitted by normalization. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile.Writer BitStream WordSimulation BitRows OrdinarySource
variable {I V : Type} [DecidableEq V] {m a : ℕ}

def bagIndex (e : V ≃ Fin m) (C : Finset V) (w : ℕ) (r : C→Bool) :=
  (bitWord (fun j : Fin w => if h : j.val<C.card then r (Coordinates.enumerate e C ⟨j.val,h⟩) else false)).toFin

def materialBag (e : V ≃ Fin m) (C : Finset V) (w : ℕ) (bits : Fin (2^w)→Bool) : Bag V :=
  ⟨C,Finset.univ.filter (fun row => bits (bagIndex e C w row)=true)⟩

theorem index_digit (e : V ≃ Fin m) (C : Finset V) (w : ℕ) (r : Fin (2^w)) (j : Fin w) (h : j.val<C.card) :
    valueBits (bagIndex e C w (rowAssignment e C r)) j = valueBits r j := by
  change ((bitWord _).getLsbD j.val)=_
  rw [bitWord_digit]
  simp [h,rowAssignment,valueBits]

theorem ranked_agree (w : ℕ) (xs : List (BitVec a)) (r k : Fin (2^w))
    (eq : ∀ j : Fin w,j.val<xs.length → valueBits r j=valueBits k j) :
    rankedValue w xs r = rankedValue w xs k := by
  funext x
  unfold rankedValue
  apply congrArg ((List.finRange w).any)
  funext j
  by_cases fit : j.val<xs.length
  · rw [eq j fit]
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt fit)]

theorem table_agree (v : I→Bool) (w : ℕ) (s : Shape (BitRows.Name I a)) (i : Site s) (f : List (List (Signed I a)))
    (r k : Fin (2^w)) (eq : ∀ j : Fin w,j.val<(words v (bagWords s i)).length → valueBits r j=valueBits k j) :
    (siteTable w s i f).run v r=(siteTable w s i f).run v k := by
  have H := ranked_agree _ _ _ _ eq
  apply Bool.eq_iff_iff.mpr
  simp only [siteTable,Block.run_thread,rawBank_value,Block.run_vector,gateRow_value,H]

def rawSite (w : ℕ) (s : Shape (BitRows.Name I a)) (f : List (List (Signed I a))) (i : Site s) :=
  SiteData.mk (rawBank w (bagWords s i)) (siteTable w s i f)

def rawLabel (e : V ≃ Fin m) (v : I→Bool) (w : ℕ) (s : Shape (BitRows.Name I (addressWidth m)))
    (f : List (List (Signed I (addressWidth m)))) (i : Site s) :=
  materialBag e (typedNames e v (bagWords s i)).toFinset w ((siteTable w s i f).run v)

theorem occurrence_site (s : Shape α) (i : Site s) (x : α) (h : x∈bagWords s i) : x∈occurrences s := by
  induction s with
  | bag => exact h
  | attach p q hp hq =>
    cases i with
    | inl i => exact List.mem_append_left _ (hp i h)
    | inr i => exact List.mem_append_right _ (hq i h)

omit [DecidableEq V] in
theorem treeOf_bounded (s : Shape α) (A : Site s→Bag V) (w : ℕ) :
    (treeOf s A).bounded w ↔ ∀i,(A i).vars.card≤w := by
  induction s with
  | bag => exact ⟨fun h _=>h,fun h=>h ()⟩
  | attach p q hp hq =>
    change (_∧_) ↔ _
    rw [hp,hq]
    constructor
    · rintro ⟨l,r⟩ (i|i)
      · exact l i
      · exact r i
    · exact fun h=>⟨fun a=>h (.inl a),fun b=>h (.inr b)⟩

theorem typed_length (e : V ≃ Fin m) (v : I→Bool) (raw : List (BitRows.Name I (addressWidth m)))
    (fit : ∀ p∈raw,(keyValue v p).toNat<m) :
    (words v raw).length=(typedNames e v raw).toFinset.card := by
  rw [words_typed e v raw fit,List.length_map,Coordinates.list_length]

theorem raw_width (e : V ≃ Fin m) (v : I→Bool) (w : ℕ) (s : Shape (BitRows.Name I (addressWidth m)))
    (f : List (List (Signed I (addressWidth m)))) (fit : ∀p∈occurrences s,(keyValue v p).toNat<m)
    (hw : (actualTree v s).bounded w) :
    (treeOf s (rawLabel e v w s f)).bounded w := by
  apply (treeOf_bounded ..).mpr
  intro i
  change (typedNames e v (bagWords s i)).toFinset.card≤w
  rw [←typed_length e v _ (fun p h=>fit p (occurrence_site s i p h))]
  exact bank_len v w s hw i

theorem raw_realize (e : V ≃ Fin m) (v : I→Bool) (w : ℕ) (s : Shape (BitRows.Name I (addressWidth m)))
    (f : List (List (Signed I (addressWidth m)))) (fit : ∀p∈occurrences s,(keyValue v p).toNat<m)
    (hw : (actualTree v s).bounded w) :
    Represents e v (originalPlan s (rawSite w s f)) (closedTree e w (treeOf s (rawLabel e v w s f))) := by
  have localFit (i : Site s) := fun p h=>fit p (occurrence_site s i p h)
  apply original_realize _ _ _ _ _ (raw_width e v w s f fit hw)
  · intro i
    exact raw_typed_bank e v w _ (localFit i)
  · intro i r
    let C := (typedNames e v (bagWords s i)).toFinset
    change (siteTable w s i f).run v r = decide (_∈(Finset.univ.filter _ : Finset (C→Bool)))
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Bool.decide_coe]
    apply table_agree
    intro j h
    exact (index_digit e C w r j ((typed_length e v _ (localFit i)) ▸ h)).symm

def coordPrice (a w S : ℕ) := 1+S*(1+w*(23*a+8))

theorem raw_cost (w : ℕ) (s : Shape (BitRows.Name I a)) (f : List (List (Signed I a))) :
    let C := coordPrice a w (occurrences s).length
    let R := C+2^w*tablePrice a w (occurrences s).length (height s) f.length (literals f)
    let P := originalPlan s (rawSite w s f)
    P.compile.gates ≤ P.layout.count*planPrice a w C R+2 := by
  dsimp only
  have bound (i : Site s) : (rawBank w (bagWords s i)).gates≤coordPrice a w (occurrences s).length :=
    (rawBank_cost ..).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (bag_len s i)) 1)
  apply original_cost _ _ _ _ bound
  intro i
  change (siteTable w s i f).gates≤_
  rw [siteTable,Block.gates_thread,Block.gates_vector]
  apply Nat.add_le_add (bound i)
  calc
    _ ≤ ∑ _i : Fin (2^w), tablePrice a w (occurrences s).length (height s) f.length (literals f) :=
      Finset.sum_le_sum (fun k _ => gateRow_cost w k s i f)
    _ = _ := by simp

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.raw_realize
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.raw_cost
