import Paper7.DNNFOriginalPublicWholeClock
import Paper7.DNNFOriginalPublicProjectionTruth

/-! End-to-end normalization on the bare binary projection description.
One fixed ordinary two-track machine reads the six controlling dimensions
itself, serializes the complete projected DAG in the old syntax, returns
its output head to zero, and halts within the sparse input bound. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter DefinitionalCNF BitStream OrdinarySource
open SourceTape SourceTape.BagSource LocalScanner ClauseScan OrdinaryFile.Writer HeaderReader CircuitLanguages CircuitLanguages.Preparation

def printer:=FamilyFile.text allStages fileSlots
abbrev compiler:=HeaderReader.ordinary printer
abbrev startMachine (xs : List Bool):=HeaderReader.begin_ printer xs
abbrev outputPort:=HeaderReader.outPort printer

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem normalization : ∃C e : ℕ,∀{V W : Type} [DecidableEq V] [DecidableEq W] {m n : ℕ}
    (visible : V≃Fin m) (hidden : W≃Fin n) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n)))
    (w : ℕ) (prune : Bool),Proper s F w→
    let xs:=ProjectionHeader.description ⟨m,n,w,prune⟩ s F []
    let g:=(plan s F w).layout.count*2^w*5
    let codec:=OrdinaryFile.file ((address m).via visible)
    ∃(t : ℕ)(D : DAG (V⊕W) g),let G:=OrdinaryFile.Writer.selected prune D
      let out:=codec.bits ⟨g,G⟩;let R:=run compiler (startMachine xs) t
      t≤C*(xs.length+2^w+1)^e ∧ compiler.table.get (code (read R))=none ∧ R.head outputPort=0 ∧
      (∀z j,R.tape outputPort z j=Relativized.RawWriter.sourceCell (Fields.word out) z j) ∧
      codec.parse out=some (⟨g,G⟩,[]) ∧ D.Decomp ∧ D.Deterministic ∧ (∀z,D.sem z D.root↔Holds F (z ∘ (joined visible hidden).symm)) ∧
      G.Decomp ∧ (∀x,G.sem x G.root↔∃y:W→Bool,Holds F (Sum.elim x y ∘ (joined visible hidden).symm)) ∧
      (prune=true→(∀(x : V→Bool)(y z : W→Bool),Holds F (Sum.elim x y ∘ (joined visible hidden).symm)→
        Holds F (Sum.elim x z ∘ (joined visible hidden).symm)→y=z)→G.Deterministic):=by
  obtain ⟨C,e,physical⟩:=ordinary_file allStages fileSlots
  refine ⟨C,e,?_⟩
  intro V W _ _ m n visible hidden s F w prune good
  obtain ⟨D,dc,dt,model,written⟩:=original_result visible hidden s F w prune good
  obtain ⟨t,fee,halt,home,content⟩:=physical (m:=m) (n:=n) s F w prune
  obtain ⟨decomp,truth⟩:=selected_truth D prune dc
  rw [written] at content
  refine ⟨t,D,fee,halt,home,content,Codec.parse_put ..,dc,dt,model,decomp,?_,?_⟩
  · intro x;exact (truth x).trans (exists_congr fun y=>model (Sum.elim x y))
  · intro mode unique
    exact (selected_model visible hidden D F prune dc dt model (fun _=>unique)).2.1 mode

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output.normalization
