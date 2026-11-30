import Paper7.NormalBarrierSparseLearnBranches
import Paper7.NativeDfsFileTerms
import Paper7.NativeDfsFilePartition

noncomputable section
namespace Paper7.NormalBarrier.SparseLearner
open LowWeight LowWeight.Physical
open SparseRecognition (Support)
open CircuitEncoding NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Access (src:α→Word) (p:α→Case):Prop where
  number:∀j:Fin 5,Prints src (fun i=>tally (numbers (p i) j))
  probe:Prints src (fun i=>[decide ((p i).cur.phase=.probe)])
  pin:Prints src (fun i=>[decide ((p i).cur.phase=.pin)])
  code:Prints src (fun i=>sourceFile (p i).C)
  zero:Prints src (fun i=>asList (p i).cur.Z)
  one:Prints src (fun i=>asList (p i).cur.O)
  rows_:Prints src (fun i=>masks (p i).cur.terms)

theorem open_state {src:α→Word} (p:α→Case) (h:Prints src (fun i=>state (p i))):Access src p:=by
  have serial:Prints src (fun i=>tuple (numbers (p i))):=h.first
  have ps:=h.second;have pin:=ps.second;have info:=pin.second;have ar:=info.second;have tail:=ar.second
  exact ⟨fun j=>serial.then_ (tuple_field (fun i=>numbers (p i)) j),ps.first,pin.first,info.first,ar.first,tail.first,tail.second⟩

theorem assemble {src:α→Word} {p:α→Case} (a:Access src p):Prints src (fun i=>state (p i)):=
  (tuple_written src (fun i=>numbers (p i)) a.number).both
    (a.probe.both (a.pin.both (a.code.both (a.zero.both (a.one.both a.rows_)))))

theorem empty_mask {src:α→Word} (w:α→ℕ) (get:Prints src (fun i=>tally (w i))):
    Prints src (fun i=>asList (∅:Support (w i))):=by
  let f:=fun _:Bool=>[false]
  apply (get.then_ (substitute _ f)).congr;intro i
  simp only [f,tally,←List.map_eq_flatMap,List.map_const',List.length_replicate,asList]
  have eq:indicator (∅:Support (w i))=fun _=>false:=by funext p;simp [indicator]
  rw [eq,List.ofFn_const]

theorem edit {src:α→Word} (p:α→Edit) (j:Prints src (fun i=>tally (p i).j)) (a:Prints src (fun i=>asList (p i).A)) (b:Bool):
    Prints src (fun i=>asList (changeSet (p i).A (p i).j b)):=
  (j.both a).then_ ((write_file b).reindex p)

theorem negated {src:α→Word} {b:α→Bool} (h:Prints src (fun i=>[b i])):Prints src (fun i=>[!b i]):=by
  apply (h.then_ (substitute _ (fun v=>[!v]))).congr
  intro i;rfl

theorem before:Prints input (fun a=>Fields.bits (query a)):=by
  have H:=open_state id (dropOne (fun _:Case=>false) state)
  have touched:=edit (fun a:Case=>⟨a.w,a.cur.Z,a.cur.pos⟩) (H.number 3) H.zero true
  have zero:Prints input (fun a=>asList (testZ a.cur)):=
    (NativeDfsLeaf.MaskFile.choose H.pin touched H.zero).congr (by intro a;cases e:a.cur.phase <;>simp [testZ,e])
  have radius_:Prints input (fun a=>tally (radius a)):=by
    have inside:=NativeDfsLeaf.MaskFile.choose H.pin (H.number 1) (constant input [])
    apply (NativeDfsLeaf.MaskFile.choose H.probe (H.number 1) inside).congr
    intro a;cases e:a.cur.phase <;>simp [id,numbers,radius,e,tally]
  let dims:=fun a:Case=>SparseResidual.dims a.C a.cur.terms.length (radius a)
  have dims_ (i:Fin 4):Prints input (fun a=>tally (dims a i)):=by
    fin_cases i
    · exact H.code.length_
    · exact H.number 0
    · exact H.number 4
    · exact radius_
  have data:=H.code.append (zero.append (H.one.append H.rows_))
  apply frame input (by decide:4≤252) dims _ dims_
  apply data.congr;intro a
  rw [SparseResidual.file,of_rows];rfl

end Paper7.NormalBarrier.SparseLearner
#print axioms Paper7.NormalBarrier.SparseLearner.before

