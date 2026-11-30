import Paper7.DNNFOriginalPublicSourceRows

/-! The actual source rows decorate the same ordinary decomposition:
every bag and subtree scope retains its names and the connectedness
and width conditions pass to the generated normalized tree. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource BitRows BitStream DefinitionalCNF WordSimulation
open SourceTape SourceTape.BagSource Origins OrdinaryFile.Writer

theorem relabel_geometry (s : Shape (Fin m)) (A : Site s→Bag (Fin m))
    (same:∀i,(A i).vars=(bagWords s i).toFinset):
    (treeOf s A).bag=s.asTree.bag ∧ (treeOf s A).scope=s.asTree.scope ∧
      (s.asTree.connected→(treeOf s A).connected):=by
  induction s with
  | bag=>exact ⟨same (),same (),fun _ _ _ _ h _=>h⟩
  | attach l r il ir=>
    let L:=fun i=>A (.inl i)
    let R:=fun i=>A (.inr i)
    obtain ⟨lb,ls,lc⟩:=il L (fun i=>same (.inl i))
    obtain ⟨rb,rs,rc⟩:=ir R (fun i=>same (.inr i))
    refine ⟨lb,congrArg₂ (·∪·) ls rs,?_⟩
    intro c
    obtain ⟨cl,cr,cut⟩:=(Tree.connected_iff ..).mp c
    apply (Tree.connected_iff ..).mpr
    refine ⟨lc cl,rc cr,?_⟩
    change (treeOf l L).scope∩(treeOf r R).scope⊆(treeOf l L).bag∩(treeOf r R).bag
    rw [ls,rs,lb,rb];exact cut

def annotated (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=treeOf s (sourceLabel s F w)
def normalized (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=closedTree (Equiv.refl _) w (annotated s F w)

theorem annotated_width (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (good:Proper s F w):
    (annotated s F w).bounded w:=by
  apply (treeOf_bounded ..).mpr;intro i
  change (bagWords s i).toFinset.card≤w
  rw [←selected_vars];exact chosen_width s F w good _

theorem source_represents (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (good:Proper s F w):
    Represents (Equiv.refl _) id (plan s F w) (normalized s F w):=by
  apply original_realize _ _ _ _ _ (annotated_width s F w good)
  · intro i
    change _ = bankPins _ (Coordinates.listing _ (bagWords s i).toFinset).values
    rw [←selected_vars];exact reference_coords ..
  · exact local_padded s F w

theorem source_normalized (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (good:Proper s F w):
    let B:=normalized s F w
    B.bag=∅ ∧ B.valid ∧ B.bounded w ∧ ∀z,B.holds z↔Holds F z:=by
  have conn:=(relabel_geometry s (sourceLabel s F w) (fun _=>rfl)).2.2 good.connected
  obtain ⟨empty,valid,width,_,truth⟩:=closed_spec (Equiv.refl _) w (annotated s F w) conn (annotated_width s F w good)
  exact ⟨empty,valid,width,fun z=>(truth z).trans (source_holds s F w good z)⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.source_represents
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.source_normalized
