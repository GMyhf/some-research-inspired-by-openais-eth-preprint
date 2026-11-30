import Paper7.DNNFOriginalPublicSelectedFields

/-! The sparse lists selected by the tape lookup are precisely the
canonical coordinates of the indicated original bags. Both legal
source-width bounds carry through the empty-parent case. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan Origins

def chosenSet (s : Shape (Fin m)) (key : Option ℕ) : Finset (Fin m):=
  key.elim ∅ (fun k=>if k<(paths s).length then (originalBag s k).toFinset else ∅)

theorem empty_names (m : ℕ) : (Coordinates.listing (Equiv.refl (Fin m)) ∅).values=[]:=by
  apply List.eq_nil_of_length_eq_zero;rw [Coordinates.list_length,Finset.card_empty]

theorem chosen_list (s : Shape (Fin m)) (key : Option ℕ) :
    chosenNames s key=(Coordinates.listing (Equiv.refl _) (chosenSet s key)).values:=by
  cases key with
  | none=>exact (empty_names m).symm
  | some k=>by_cases bound:k<(paths s).length <;> simp [chosenNames,chosenSet,bound,nameList,empty_names]

theorem original_width (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (good : Proper s F w) (k : Fin (paths s).length) :
    (originalBag s k.val).toFinset.card≤w:=by
  obtain ⟨b,hit,actual⟩:=real_bag s k
  have same:originalBag s k.val=b:=Option.some.inj ((physical_bag s k).symm.trans hit)
  rw [same,actual];exact good.width _

theorem chosen_width (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (good : Proper s F w) (key : Option ℕ) :
    (chosenSet s key).card≤w:=by
  cases key with
  | none=>simp [chosenSet]
  | some k=>by_cases bound:k<(paths s).length
            · simpa only [chosenSet,Option.elim_some,if_pos bound] using original_width s F w good ⟨k,bound⟩
            · simp [chosenSet,bound]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.chosen_width
