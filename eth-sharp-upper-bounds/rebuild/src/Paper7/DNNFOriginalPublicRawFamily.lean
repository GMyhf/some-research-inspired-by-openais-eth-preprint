import Paper7.DNNFOriginalPublicMeasuredHeads

/-! The original physical grammar scans produce one actual record file
for an arbitrary fixed row template at its five measured head values.
The first records seed precisely the original uncompressed payload. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode Stmt Emitter Fold.FinalCall Interpreter
open SourceTape SourceTape.BagSource LocalScanner ClauseScan
set_option maxRecDepth 8192

def initialScan (A : Family 5):=Fold.FinalCall.first capture A.recordPrinter.scratch
def finalScan (A : Family 5):=Fold.FinalCall.second rawPass A.recordPrinter selected
def rawCount (A : Family 5):=Fold.FinalCall.width registerCount A.recordPrinter.scratch
def outputRows (A : Family 5) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=Raw.seeds 0 (bitsOf s F)++A.rows (extracted s F w)
def preparationCost (L a w : ℕ) (A : Family 5):=
  firstCost L a w+nextCost L a w+4*(a+w+L)+A.recordPrinter.fee.eval (box L a w)

theorem generated {m : ℕ} (A : Family 5) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):
    let a:=addressWidth m
    let L:=inputLength s F
    let xs:=Raw.file a w (bitsOf s F)
    ∃(p q : ℕ) (mid last : Store RecordSource.Sym (rawCount A)),p+q≤preparationCost L a w A ∧
      Fold.Pass (initialScan A) (Fold.Replay.zero _ _) xs p mid ∧ Fold.Pass (finalScan A) mid xs q last ∧
      last.out=Compare.file (outputRows A s F w):=by
  let a:=addressWidth m
  let L:=inputLength s F
  let ys:=bitsOf s F
  let xs:=Raw.file a w ys
  let seed:=Compare.file (Raw.seeds 0 ys)
  let P:=A.recordPrinter
  let mid:=Raw.running .tree 0 a (preparedBank a w ys)
  let last:=terminalBank s F w
  obtain ⟨u,hu,h1⟩:=raw_measure a w ys
  obtain ⟨v,hv,h2⟩:=raw_generate s F w
  change Fold.Pass capture (Fold.Replay.zero _ registerCount) xs u mid at h1
  change Fold.Pass rawPass mid xs v last at h2
  have lxs : xs.length=a+w+L:=by simp only [xs,Raw.file,List.length_append,List.length_replicate,List.length_map];rfl
  have alive:xs≠[]:=by
    intro bad
    have l:=congrArg List.length bad
    rw [lxs,List.length_nil] at l
    have positive:0<L:=payload_positive s F
    omega
  have B:=count_pass h1 P.scratch 0
  change Fold.Pass _ (state (fun _ : Fin registerCount=>0) P.scratch 0 []) xs _ _ at B
  rw [Nat.zero_add,zero_bank] at B
  have vals:last.reg ∘ selected=extracted s F w:=selected_heads s F w
  have bounds:∀i,last.reg (selected i)≤box L a w:=by
    intro i
    change (last.reg ∘ selected) i≤_
    rw [vals]
    exact bounds_extracted s F w i
  obtain ⟨q,hq,C⟩:=terminal_pass h2 P selected seed alive bounds
  rw [vals] at C
  have output:seed++P.text (extracted s F w)=Compare.file (outputRows A s F w):=by
    rw [show P=A.recordPrinter from rfl,A.record_file,outputRows,Compare.add_file]
    rfl
  rw [output] at C
  change u≤firstCost L a w at hu
  change v≤nextCost L a w at hv
  refine ⟨_,q,_,_,?_,B,C,rfl⟩
  unfold preparationCost
  rw [lxs] at hq ⊢
  change u+(a+w+L)+q≤firstCost L a w+nextCost L a w+4*(a+w+L)+A.recordPrinter.fee.eval (box L a w)
  change q≤v+3*(a+w+L)+A.recordPrinter.fee.eval (box L a w) at hq
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.generated
