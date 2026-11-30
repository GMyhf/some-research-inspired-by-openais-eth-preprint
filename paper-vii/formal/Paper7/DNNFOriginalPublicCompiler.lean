import Paper7.DNNFOriginalPublicNormalization
import Paper7.DNNFOriginalPublicBinarySource

/-! The complete original-input compiler theorem includes the physical
input format, both measured input passes, the six genuine head values,
the full occupied output tape, its decoding and its logical relation. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Emitter DefinitionalCNF BitStream OrdinarySource
open SourceTape SourceTape.BagSource LocalScanner ClauseScan OrdinaryFile.Writer HeaderReader CircuitLanguages CircuitLanguages.Preparation
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def measuredPasses (m n w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (xs : List Bool):Prop:=
  let mid:=HeaderReader.middle (addressWidth (m+n)) (addressWidth m) w xs (bitsOf s F)
  let dst:=HeaderReader.terminal (m:=m) (n:=n) s F w xs
  ∃u v,Fold.Pass firstCode (Fold.Replay.zero RecordSource.Sym fullCount) xs u mid ∧
    Fold.Pass secondCode mid xs v dst ∧ dst.reg ∘ readKeys=geometry6 (m:=m) (n:=n) s F w

theorem fixed_control (r u k : ℕ) (xs : List Bool):
    (Fold.Replay.homeSeed r u k binarySymbol xs).register=(Fold.Replay.homeSeed r u k binarySymbol []).register:=by
  simp only [Fold.Replay.homeSeed,FamilyFile.Home.initial,TrackPairs.media,FamilyFile.Home.source,
    Sequential.leftState,FamilyFile.Home.frame,Fold.Replay.dualSeed,Fold.Replay.source,
    RecordSource.Physical.Producer.bootConfig,MultiTape.Placement.fill,Fold.Replay.start,Fold.Replay.raw]

set_option maxHeartbeats 1200000 in
theorem raw_normalization : ∃C power : ℕ,∀{V W : Type} [DecidableEq V] [DecidableEq W] {m n : ℕ}
    (visible : V≃Fin m) (hidden : W≃Fin n) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n)))
    (w : ℕ) (prune : Bool),Proper s F w→
    let xs:=ProjectionHeader.description ⟨m,n,w,prune⟩ s F []
    let g:=(plan s F w).layout.count*2^w*5
    let codec:=OrdinaryFile.file ((address m).via visible);let boot:=startMachine xs
    (boot.register=(startMachine []).register ∧ (∀i,boot.head i=0) ∧
      ∀i z j,boot.tape i z j=if i=HeaderReader.inputPort printer then Relativized.RawWriter.sourceCell (Fields.word xs) z j else false) ∧
    measuredPasses m n w s F xs ∧ ∃(t : ℕ)(D : DAG (V⊕W) g),let G:=OrdinaryFile.Writer.selected prune D
      let out:=codec.bits ⟨g,G⟩;let R:=run compiler boot t
      t≤C*(xs.length+2^w+1)^power ∧ compiler.table.get (code (read R))=none ∧ R.head outputPort=0 ∧
      (∀z j,R.tape outputPort z j=Relativized.RawWriter.sourceCell (Fields.word out) z j) ∧
      codec.parse out=some (⟨g,G⟩,[]) ∧ D.Decomp ∧ D.Deterministic ∧ (∀z,D.sem z D.root↔Holds F (z ∘ (joined visible hidden).symm)) ∧
      G.Decomp ∧ (∀x,G.sem x G.root↔∃y:W→Bool,Holds F (Sum.elim x y ∘ (joined visible hidden).symm)) ∧
      (prune=true→(∀(x : V→Bool)(y z : W→Bool),Holds F (Sum.elim x y ∘ (joined visible hidden).symm)→
        Holds F (Sum.elim x z ∘ (joined visible hidden).symm)→y=z)→G.Deterministic):=by
  obtain ⟨C,e,normalized⟩:=normalization
  refine ⟨C,e,?_⟩
  intro V W _ _ m n visible hidden s F w prune good
  let xs:=ProjectionHeader.description ⟨m,n,w,prune⟩ s F []
  obtain ⟨u,_,first_⟩:=HeaderReader.first_pass m n w prune (bitsOf s F)
  obtain ⟨v,_,second_⟩:=HeaderReader.second_pass (m:=m) (n:=n) s F w prune
  refine ⟨⟨fixed_control (codeBits (writerFirst printer)) (codeBits (writerLast printer)) (writerCount printer) xs,binary_initial printer xs⟩,⟨u,v,first_,second_,terminal_values ..⟩,?_⟩
  exact normalized visible hidden s F w prune good

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output.raw_normalization
