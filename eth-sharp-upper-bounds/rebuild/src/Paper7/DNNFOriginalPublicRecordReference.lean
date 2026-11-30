import Paper7.DNNFOriginalPublicRecordMeaning

/-! The materialized source records coincide bit for bit with the
existing sparse normalizer, applied to the actual original local tables.
A Boolean-valued pin index here only describes the comparison target;
the source-tape machine obtains these values by the preceding scans. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagScan Origins OrdinaryFile.Writer

def reference (s : Shape (Fin m)) (F : CNF (Fin m)) (w k : ℕ) : SiteData Bool (addressWidth m) w:=
  ⟨.wire (bankPins (Equiv.refl _) (chosenNames s (some k))),.wire (fun r=>localValue s F w r.val k)⟩

theorem port_word (xs : List (Fin m)) (u : Fin w) (p : Port (addressWidth m)) :
    bankPins (Equiv.refl _) xs (u,p)=StableFilter.packed xs u.val (offset p):=by
  cases p with
  | present=>rfl
  | bit j=>cases h:xs[u.val]? with
    | none=>simp [bankPins,pins,wordValue,StableFilter.packed,StableFilter.word,offset,h]
    | some x=>simp [bankPins,pins,wordValue,StableFilter.packed,StableFilter.word,offset,h]

theorem reference_coords (s : Shape (Fin m)) (F : CNF (Fin m)) (w k : ℕ):
    ((reference s F w k).coords.run id)=bankPins (Equiv.refl _) (Coordinates.listing (Equiv.refl _) (chosenSet s (some k))).values:=by
  change bankPins (Equiv.refl _) (chosenNames s (some k))=_
  rw [chosen_list]

theorem parent_coords (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (p : Option ℕ):
    ((Origins.bank (reference s F w) p).run id)=bankPins (Equiv.refl _) (Coordinates.listing (Equiv.refl _) (chosenSet s p)).values:=by
  cases p with
  | some k=>exact reference_coords s F w k
  | none=>
    funext q
    obtain ⟨u,p⟩:=q
    rw [port_word,←chosen_list]
    change false=StableFilter.packed ([] : List (Fin m)) u.val (offset p)
    exact (vacant ..).symm

theorem reference_edge (s : Shape (Fin m)) (F : CNF (Fin m)) (w c : ℕ) (p : Option ℕ) (h : Fin w) (good : Proper s F w):
    ((Origins.fields (reference s F w) (.edge c p h)).run id)=sourcePins s F w (.edge c p h):=by
  let C:=chosenSet s (some c)
  let P:=chosenSet s p
  let D:=diffNames (Equiv.refl _) C P
  let keys:=Sum.elim (bankPins (w:=w) (Equiv.refl (Fin m)) (Coordinates.listing (Equiv.refl _) C).values)
    (bankPins (w:=w) (Equiv.refl (Fin m)) (Coordinates.listing (Equiv.refl _) P).values)
  let E:=(edgeBlock (addressWidth m) w).run keys
  change (edgeFields h).run ((edgeBlock _ w).run (Sum.elim ((reference s F w c).coords.run id) ((Origins.bank (reference s F w) p).run id)))=_
  rw [reference_coords,parent_coords]
  change (edgeFields h).run E=_
  have present (q : Port (addressWidth m)):E (.inr (h,q))=StableFilter.packed D h.val (offset q):=
    (edge_names (Equiv.refl _) w C P (chosen_width s F w good _) (chosen_width s F w good _) (h,q)).trans (port_word ..)
  have coord (q : Bank (addressWidth m) w):E (.inl (h.succ,q))=StableFilter.packed
      (Coordinates.listing (Equiv.refl _) (C\(D.take (h.val+1)).toFinset)).values q.1.val (offset q.2):=
    (edge_bag (Equiv.refl _) w C P (chosen_width s F w good _) (chosen_width s F w good _) h.succ q).trans (port_word ..)
  funext pin
  cases pin with
  | coordinate q=>exact coord q
  | kind k=>cases k with
    | leaf=>rfl
    | join=>rfl
    | pass=>exact congrArg Bool.not (present .present)
    | forget=>exact present .present
  | label j=>exact present (.bit j)
  | allowed=>rfl

theorem reference_fields (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (good : Proper s F w) (r : Row w):
    ((Origins.fields (reference s F w) r).run id)=sourcePins s F w r:=by
  cases r with
  | edge c p h=>exact reference_edge s F w c p h good
  | leaf k=>
    funext p;rw [Origins.fields,basic_value]
    cases p with
    | coordinate q=>exact port_word _ q.1 q.2
    | kind z=>cases z <;> rfl
    | label=>rfl
    | allowed=>rfl
  | join k=>
    funext p;rw [Origins.fields,basic_value]
    cases p with
    | coordinate q=>exact port_word _ q.1 q.2
    | kind z=>cases z <;> rfl
    | label=>rfl
    | allowed=>rfl
  | lift parent=>
    funext p;rw [Origins.fields,basic_value]
    cases p with
    | coordinate q=>rw [parent_coords,←chosen_list];exact port_word _ q.1 q.2
    | kind z=>cases z <;> rfl
    | label=>rfl
    | allowed=>rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.reference_fields
