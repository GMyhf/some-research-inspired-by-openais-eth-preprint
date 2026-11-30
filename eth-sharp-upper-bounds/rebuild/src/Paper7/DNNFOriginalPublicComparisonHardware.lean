import Paper7.DNNFOriginalPublicComparisonFile
import Paper7.WordMultiTapeProducerRows

/-! The complete comparison, from finite field-position words and the
original bits through the generated, rewound and executed record tape,
is one fixed thirteen-tape ordinary machine. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Compare
open WordSimulation WordSimulation.MultiTape
open OrdinarySource OrdinaryFile.Writer DefinitionalCNF BitStream

def fieldMachine := RecordSource.Physical.Producer.hardware emitter
def fieldStart (x y t a : ℕ) (src : List Bool) := RecordSource.Physical.Producer.bootConfig (zeroStart x y t a) (input src)
def fullBound (t a : ℕ) := t+bound t a+8*((4*a+1)*(6*(t+3)+3))+15

theorem field_run {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (left right : NameField s F) :
    let a:=addressWidth m
    let src:=(sourceCodec (address m)).bits (s,F)
    let L:=src.length
    ∃x y,x+a≤L ∧ y+a≤L ∧ ∃t,t≤fullBound L a ∧
      let R:=MultiTape.run fieldMachine (fieldStart x y L a src) t
      R.tape 11 L 0=(rawLess a false).run (assignments s F left right) () ∧
        fieldMachine.table[MultiTape.code (MultiTape.read R)]=none := by
  let a:=addressWidth m
  let src:=(sourceCodec (address m)).bits (s,F)
  let L:=src.length
  obtain ⟨x,hx,lv,_⟩:=left.located s F
  obtain ⟨y,hy,rv,_⟩:=right.located s F
  obtain ⟨u,hu,end_,bytes,halt⟩:=record_output x y L a hx hy
  obtain ⟨t,ht,bit,stop⟩:=RecordSource.Physical.Producer.boolean_rows emitter (zeroStart x y L a) (program x y L a) (input src) u end_ bytes halt
  have small:=Flat.line_fee _ _ (bounded x y L a hx hy)
  rw [count] at small
  have compare:=source_comparison (input src) x y L a hx hy (assignments s F left right) (fun j=>(lv j).symm) (fun j=>(rv j).symm)
  refine ⟨x,y,hx,hy,t,?_,(bit L).trans compare,stop⟩
  change t≤fullBound L a
  unfold fullBound
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Compare
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Compare.field_run
