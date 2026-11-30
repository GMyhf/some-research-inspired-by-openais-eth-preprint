import Paper7.DNNFOriginalRawBags

/-! Pull back the geometry and truth of the physical input, including the
canonical row selected by each global typed assignment. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile.Writer BitStream WordSimulation BitRows OrdinarySource DefinitionalCNF
variable {I V : Type} [DecidableEq V] {m a : ℕ}

theorem global_typed (e : V ≃ Fin m) (C : Finset V) (w : ℕ) (z : V→Bool) :
    bagIndex e C w (fun x=>z x.val) = globalIndex w ((Coordinates.listing e C).values.map (repr e)) (liftValues e z) := by
  apply valueBits_inj w
  funext j
  change (bitWord _).getLsbD j.val = (bitWord _).getLsbD j.val
  rw [bitWord_digit,bitWord_digit,List.getElem?_map]
  by_cases hj : j.val<C.card
  · have H : j.val<(Coordinates.listing e C).values.length := (Coordinates.list_length e C).symm ▸ hj
    simp only [dif_pos hj,List.getElem?_eq_getElem H,Option.map_some,Option.elim_some,liftValues,recover_repr]
    rfl
  · have H : (Coordinates.listing e C).values.length≤j.val := by rw [Coordinates.list_length]; omega
    simp [hj,List.getElem?_eq_none H]

omit [DecidableEq V] in
theorem treeOf_holds (s : Shape α) (labels : Site s→Bag V) (z : V→Bool) :
    (treeOf s labels).holds z ↔ ∀i,(labels i).holds z := by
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

theorem raw_truth (e : V ≃ Fin m) (v : I→Bool) (w : ℕ) (s : Shape (BitRows.Name I (addressWidth m)))
    (f : List (List (Signed I (addressWidth m)))) (fit : ∀p∈occurrences s,(keyValue v p).toNat<m)
    (conn : (actualTree v s).connected) (cover : (actualTree v s).primal (f.map (List.map (actual v))))
    (hw : (actualTree v s).bounded w) (z : V→Bool) :
    (treeOf s (rawLabel e v w s f)).holds z ↔ Holds (f.map (List.map (actual v))) (liftValues e z) := by
  rw [treeOf_holds,←tables_source v w s f _ conn cover hw]
  apply forall_congr'
  intro i
  let raw := bagWords s i
  let C := (typedNames e v raw).toFinset
  have keys := words_typed e v raw (fun p h=>fit p (occurrence_site s i p h))
  change ((fun x : C=>z x.val) ∈ (Finset.univ.filter (fun row => (siteTable w s i f).run v (bagIndex e C w row)=true))) ↔ _
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,tables,bundle_run]
  rw [global_typed e C w z,←keys]

def Corresponds (g : V→BitVec a) (v : I→Bool) (s : Shape (BitRows.Name I a)) (A : Site s→Bag V) :=
  ∀ i x,x∈(A i).vars ↔ g x∈(actualTree v s).atBag (siteOf v s i)

omit [DecidableEq V] in
theorem match_root (g : V→BitVec a) (v : I→Bool) (s : Shape (BitRows.Name I a)) (A : Site s→Bag V)
    (hit : Corresponds g v s A) (x : V) : x∈(treeOf s A).bag ↔ g x∈(actualTree v s).bag := by
  induction s with
  | bag => exact hit () x
  | attach p _ hp _ => exact hp (fun j=>A (.inl j)) (fun j=>hit (.inl j))

theorem match_scope (g : V→BitVec a) (v : I→Bool) (s : Shape (BitRows.Name I a)) (A : Site s→Bag V)
    (hit : Corresponds g v s A) (x : V) : x∈(treeOf s A).scope ↔ g x∈(actualTree v s).scope := by
  induction s with
  | bag => exact hit () x
  | attach p q hp hq =>
    simp only [treeOf,actualTree,Tree.scope,Finset.mem_union]
    exact or_congr (hp _ (fun j=>hit (.inl j))) (hq _ (fun j=>hit (.inr j)))

theorem match_connected (g : V→BitVec a) (v : I→Bool) (s : Shape (BitRows.Name I a)) (A : Site s→Bag V)
    (hit : Corresponds g v s A) (conn : (actualTree v s).connected) : (treeOf s A).connected := by
  induction s with
  | bag => exact fun _ _ _ h _=>h
  | attach p q hp hq =>
    let L := fun j=>A (.inl j)
    let R := fun j=>A (.inr j)
    have lp : Corresponds g v p L := fun j=>hit (.inl j)
    have rq : Corresponds g v q R := fun j=>hit (.inr j)
    obtain ⟨pc,qc,edge⟩ := (Tree.connected_iff _ _).mp conn
    apply (Tree.connected_iff _ _).mpr
    refine ⟨hp L lp pc,hq R rq qc,?_⟩
    intro x hx
    obtain ⟨l,r⟩ := Finset.mem_inter.mp hx
    have mid := edge (Finset.mem_inter.mpr ⟨(match_scope g v p L lp x).mp l,(match_scope g v q R rq x).mp r⟩)
    exact Finset.mem_inter.mpr ⟨(match_root g v p L lp x).mpr (Finset.mem_inter.mp mid).1,
      (match_root g v q R rq x).mpr (Finset.mem_inter.mp mid).2⟩

theorem raw_connected (e : V ≃ Fin m) (v : I→Bool) (w : ℕ) (s : Shape (BitRows.Name I (addressWidth m)))
    (f : List (List (Signed I (addressWidth m)))) (fit : ∀p∈occurrences s,(keyValue v p).toNat<m)
    (conn : (actualTree v s).connected) : (treeOf s (rawLabel e v w s f)).connected := by
  apply match_connected (repr e) v s _ _ conn
  intro i x
  let b := bagWords s i
  have R : (typedNames e v b).map (repr e)=b.map (keyValue v) := unpack_round_trip e _ (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact fit p (occurrence_site s i p hp))
  rw [bag_words]
  change x∈(typedNames e v b).toFinset ↔ repr e x∈(b.map (keyValue v)).toFinset
  rw [←R]
  simp [(repr_injective e).eq_iff]

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.raw_truth
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.raw_connected
