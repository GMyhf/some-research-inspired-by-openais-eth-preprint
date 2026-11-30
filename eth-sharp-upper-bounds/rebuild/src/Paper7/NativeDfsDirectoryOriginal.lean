import Paper7.NativeDfsDirectoryBundle
import Paper7.NativeDfsPointChild

noncomputable section
namespace Paper7.NativeDfsNetwork.Directory.File
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable
open NativeGraphLabels NativeGraphMeasure NativeGraphTrial NativeGraphCounter NativeBinary NativeGraphQuery NativeDfsNetwork.Scan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def nameFile (x:Fin E→Fin V) (y:Fin E→Fin B) (d:Fin a) (g:Fin 64) (next:ℕ):List Bool:=
  let r:=rowGroup x y d;let c:=colGroup x y d
  let child:=RawFamily.binarySource (by decide:4≤252) (NativeGraphMeasure.values (childE x y r c g) (childV r c g) (packets (graphTag x y a)) next) (childBytes x y d g)
  Scratch.Map.record (Fields.bits child)++directory (sum_ E V B a) x y d g

theorem raw:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^b) ∧
    ∀E V B a (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool) (d:Fin a) (g:Fin 64) (next:ℕ),
    W a≤E+1→packets (graphTag x y a)≤3*E→next≤E→
    Fields.bits (f (RawFamily.binarySource (by decide:14≤252) (parentDims E V B a d.val g.val next) (rawEdges x y Y X)))=
      nameFile x y d g next:=by
  obtain ⟨D,o,f,A,b,survey,done_⟩:=measure_file
  obtain ⟨M,m,q,C,t,writer,writes⟩:=physical (by decide:19≤252) build (NativeGraphEmbed.place bundle args10 base smallLimit) smallLimit finish
  obtain ⟨K,c,clock⟩:=NativeGraphProgram.composed survey writer
  refine ⟨call D o M,Preparation.slot o m,q∘f,K,c,clock,?_⟩
  intro E V B a x y Y X d g next we density bounded
  let src:=parentDims E V B a d.val g.val next
  let xs:=rawEdges x y Y X;let v:=observed src;let t:=coord E V B a d.val g.val next
  have keys:Family.Window.args args10 v=t:=arg_values src
  have UV:Scan.limit.eval t=sum_ E V B a:=by simp only [Scan.limit,t,coord,Term.lifted];exact budget_ ..
  have sz:smallLimit.eval v=Scan.limit.eval t:=(Family.Window.term_value ..).trans (congrArg (Scan.limit.eval ·) keys)
  have pos:0<smallLimit.eval v:=by rw [sz,UV];unfold sum_;omega
  have first_:f (RawFamily.binarySource (by decide) src xs)=measured src xs:=done_ src xs we d.isLt.le
  have printed:=writes v (pre src xs) pos
  have mid:=relocated bundle src x y Y X
  have result:=written x y Y X d g next we density bounded
  change Fields.bits (q (f _))=_
  rw [first_];exact printed.trans (mid.trans result)

end Paper7.NativeDfsNetwork.Directory.File
#print axioms Paper7.NativeDfsNetwork.Directory.File.raw
