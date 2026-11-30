import Paper7.DNNFOriginalPublicClauseMachine
import Paper7.DNNFOriginalPublicJointExecution
import Paper7.WordMultiTapeLastPass

/-! Five actual terminal parser heads hold the payload length, address
width, bag width, number of original bags and number of assignment rows.
The tree-event count is recovered from binary-tree traversal. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode Stmt Call Emitter
open SourceTape SourceTape.BagSource LocalScanner ClauseScan
set_option maxRecDepth 8192

def selectedKey : Fin 5→Key:=![.raw,.digits,.width,.bags,.masks]
def selected (i : Fin 5) : Fin registerCount:=child 4 (child 43 (pointer (selectedKey i)))
def extracted (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):Fin 5→ℕ:=
  ![inputLength s F,addressWidth m,w,(paths s).length,2^w]
def terminalBank (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=
  Raw.running .done 0 (addressWidth m) (jointEnd s F w (Compare.file (schedule s F w)))

theorem selected_heads (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):
    (terminalBank s F w).reg ∘ selected=extracted s F w:=by
  funext i
  change (terminalBank s F w).reg (selected i)=_
  simp only [terminalBank,Raw.running,selected,at_child,jointEnd,Fold.Product.bank]
  fin_cases i <;> rfl

theorem tree_counts (s : Shape V):(postorder s).length+1=2*(paths s).length:=by
  induction s with
  | bag=>rfl
  | attach l r hl hr=>simp only [postorder,paths,List.length_append,List.length_map,List.length_cons,List.length_nil];omega

theorem payload_positive (s : Shape (Fin m)) (F : CNF (Fin m)):0 < inputLength s F:=by
  have events:=OriginExecution.event_limit s F
  change (preorder s).length≤ inputLength s F at events
  rw [←PrefixFile.counts] at events
  have pos:0<(postorder s).length:=by cases s <;> simp [postorder]
  omega

theorem bounds_extracted (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):
    ∀i,extracted s F w i≤box (inputLength s F) (addressWidth m) w:=by
  obtain ⟨l,a,h,r⟩:=box_limits (inputLength s F) (addressWidth m) w
  have events:=OriginExecution.event_limit s F
  change (preorder s).length≤ inputLength s F at events
  rw [←PrefixFile.counts] at events
  intro i
  fin_cases i
  · exact l
  · exact a
  · exact h
  · exact (bag_events s).trans (events.trans l)
  · exact r

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.selected_heads
