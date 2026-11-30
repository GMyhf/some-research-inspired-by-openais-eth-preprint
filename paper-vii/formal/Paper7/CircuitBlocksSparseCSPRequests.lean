import Paper7.CircuitBlocksSparseCSPLocal
import Paper7.NativeDfsRawFiles

noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP
open Boundary Boundary.Source Boundary.BlockEntry Boundary.Deployment
open NativeDfsControl NativeDfsControl.Files CircuitEncoding
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter
attribute [local irreducible] Files.Prints Source.sourceFile
set_option maxHeartbeats 1800000

theorem difference {α:Type} {src:α→Files.Word} {a b:α→ℕ}
    (one:Prints src (fun p=>tally (a p))) (two:Prints src (fun p=>tally (b p))) :
    Prints src (fun p=>tally (a p-b p)) := by
  let ns:=fun t=>![a t,b t]
  have v (i:Fin 2) : Prints src (fun t=>tally (ns t i)):=by fin_cases i <;> first|exact one|exact two
  exact term src (by decide:2≤252) ns v ((Term.var 0).minus (.var 1))

theorem bare_question : Prints Job.old (fun q=>q.question.source) :=
  (copy Job.old).first.first.both (copy Job.old).second

theorem num : Prints Job.old (fun q=>tally q.i.val) := bare_question.then_ (get_number.reindex Job.question)
theorem par (i:Fin 5) : Prints Job.old (fun q=>tally (q.x.partition.env i)) :=
  bare_question.then_ ((get_parameter i).reindex Job.question)
theorem predicates : Prints Job.old (fun q=>tally q.x.v) := by
  have b:Prints Job.old (fun q=>tally q.x.b):=par 3
  have w:Prints Job.old (fun q=>tally q.x.w):=par 1
  exact (difference b w.successor).congr (fun q=>congrArg tally (by change q.x.v+(q.x.w+1)-(q.x.w+1)=q.x.v;omega))
theorem records : Prints Job.old (fun q=>tally q.x.I) := by
  have g:Prints Job.old (fun q=>tally q.x.g):=par 2
  exact (difference g predicates.successor).congr (fun q=>congrArg tally (by change q.x.I+(q.x.v+1)-(q.x.v+1)=q.x.I;omega))

theorem bare_archive : Prints Job.old (fun q=>Reader.plain q.x) := by
  let p:=fun q:Job=>q.x.partition
  have old:Prints Job.old (fun q=>(p q).original):=(copy Job.old).first.first
  have src:Prints Job.old (fun q=>(p q).normal):=old.then_ (normalized.reindex p)
  exact src.then_ (rawPayload (by decide:5≤252) (fun q=>(p q).env) (fun q=>Reader.plain q.x) (.var 0) (fun _=>rfl))

theorem predicate_inputs : Prints (Job.old∘(Subtype.val:Active→Job)) Active.args := by
  let src:=Job.old∘(Subtype.val:Active→Job)
  let ns:=fun c:Active=>Reader.fields c.val.x c.name
  let raw:=fun c:Active=>Reader.plain c.val.x++List.ofFn c.spin
  have heads (i:Fin 7):Prints src (fun c=>tally (ns c i)):=by
    fin_cases i
    · exact (par 0).reindex Subtype.val
    · exact (par 1).reindex Subtype.val
    · exact (par 2).reindex Subtype.val
    · exact (par 3).reindex Subtype.val
    · exact (par 4).reindex Subtype.val
    · exact num.reindex Subtype.val
    · exact records.reindex Subtype.val
  have ports:Prints src (fun c:Active=>List.ofFn c.spin):=((copy Job.old).second.second.reindex (Subtype.val:Active→Job)).congr active_spins
  have base:=frame src (by decide:7≤252) ns raw heads ((bare_archive.reindex Subtype.val).append ports)
  obtain ⟨D,o,F,C,e,clock,printed⟩:=NativePhysicalSlots.Stream.physical (by decide:7≤252) Reader.pre Reader.display Reader.limit Reader.cap
  apply base.raw clock
  intro c
  exact (printed (ns c) (raw c) (Nat.zero_lt_succ _)).trans (Reader.measured c.val.x (Active.name c) (Active.spin c))

theorem predicate_request : Prints (Job.old∘(Subtype.val:Active→Job)) (fun c:Active=>c.val.p.call c.name c.args) :=
  ((copy Job.old).first.second.reindex Subtype.val).both ((num.reindex Subtype.val).both predicate_inputs)

theorem active_machine (D:Decider) (o:Fin D.k) :
    ∃L:Decider,∃l:Fin L.k,∃A e:ℕ,∀(c:Active) (T W:ℕ),Evaluates c.val.p D o T W→
    let P:=A*(c.val.old.length+2)^e
    ∃u≤P+T,FileCall.Returns L l (Fields.word c.val.old) (Fields.word c.val.result) u (P+W) := by
  let src:=Job.old∘(Subtype.val:Active→Job)
  let out:=fun c:Active=>[c.val.p.eval c.name c.args]
  have finish:Prints (fun c=>pair (out c) (src c)) (fun c=>c.val.result):=by
    apply (((copy (fun c=>pair (out c) (src c))).first.tag false).tag false).congr
    intro c;exact (active_result c).symm
  obtain ⟨L,l,A,e,work⟩:=callback predicate_request finish D o
  refine ⟨L,l,A,e,?_⟩
  intro c T W local_
  have len:c.args.length=(c.val.x.scope c.name).length:=by simp [Active.args,Shape.ordered]
  obtain ⟨t,ht,result⟩:=local_ c.name c.args len
  obtain ⟨v,hv,done_⟩:=work c t W result
  exact ⟨v,hv.trans (Nat.add_le_add_left ht _),done_⟩

end Paper7.CircuitBlocks.SparseCSP
#print axioms Paper7.CircuitBlocks.SparseCSP.predicate_inputs
#print axioms Paper7.CircuitBlocks.SparseCSP.active_machine
