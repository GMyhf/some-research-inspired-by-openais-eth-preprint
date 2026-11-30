import Paper7.OrdinaryMenuRecordHead
import Paper7.NativeValuePublicRounds
import Paper7.NormalBarrierTracePhysicalClock

/-! Ordinary prefixes, continuations and suffixes for adaptive rounds.
The suspended file remembers the old state, the remaining original
ordered queries, and exactly the bits already returned. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OraclePost
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation Scratch.Map NormalBarrier MainUniform Numbers
open RecordHead (Num Flag at_bit)
attribute [local irreducible] Prints Computes
abbrev Visit {U:Type} (T:U→ℕ):=(x:U)×Fin (T x)
structure Bank {U:Type} (A:Files.Word→Bool) (T:U→ℕ) (S:U→ℕ→Files.Word) (answer:U→Bool) where
  queries:Visit T→List Files.Word
  prepare:Prints (TraceClock.from_ T S) (fun z=>records (queries z))
  finish:Prints (fun z=>pair (TraceClock.from_ T S z) ((queries z).map A)) (TraceClock.into T S)
  readout:Prints (fun x=>S x (T x)) (fun x=>[answer x])
theorem bank {U:Type} {A:Files.Word→Bool} {T:U→ℕ} {S:U→ℕ→Files.Word} {answer:U→Bool}
    (step:Post A (TraceClock.from_ T S) (TraceClock.into T S))
    (readout:Prints (fun x=>S x (T x)) (fun x=>[answer x])):Nonempty (Bank A T S answer):=by
  obtain ⟨reply,⟨qs,prepared,equal⟩,post⟩:=step
  have same: (fun x=>(qs x).map A)=reply:=funext equal
  rw [←same] at post
  exact ⟨⟨qs,Capped.totalize prepared,Capped.totalize post,readout⟩⟩
variable {U:Type} {A:Files.Word→Bool} {T:U→ℕ} {S:U→ℕ→Files.Word} {answer:U→Bool}
variable (B:Bank A T S answer)
def start (s:Files.Word):Files.Word:=true::false::false::s
def done_ (b:Bool):Files.Word:=[false,true,b]
def next (v:Visit T):Files.Word:=if v.2.val+1=T v.1 then done_ (answer v.1) else start (S v.1 (v.2.val+1))
private theorem head {α:Type}(b:α→Bool)(w:α→Files.Word):Prints (fun x=>b x::w x) (fun x=>[b x]):=by
  have index:Num (fun x=>b x::w x) (fun _=>0):=constant _ []
  apply (at_bit (copy (fun x=>b x::w x)) index).congr
  intro x;rfl
include B in
theorem next_file:Prints (TraceClock.into T S) (next (S:=S) (answer:=answer)):=by
  let flag:=fun v:Visit T=>decide (v.2.val+1=T v.1)
  let body:=fun v:Visit T=>S v.1 (v.2.val+1)
  have bit_:Prints (TraceClock.into T S) (fun v=>[flag v]):=head flag body
  have bare:Prints (TraceClock.into T S) body:=dropOne flag body
  apply chooseOn (TraceClock.into T S) (next (S:=S) (answer:=answer)) flag bit_
  · let D:={v:Visit T//flag v=true}
    have last_:∀p:D,p.1.2.val+1=T p.1.1:=fun p=>of_decide_eq_true p.property
    have word:Prints (TraceClock.into T S ∘ Subtype.val (p:=fun v=>flag v=true)) (fun p=>S p.1.1 (T p.1.1)):=
      (bare.reindex Subtype.val).congr (fun p=>congrArg (S p.1.1) (last_ p))
    apply ((word.then_ (B.readout.reindex (fun p:D=>p.1.1))).tag true |>.tag false).congr
    intro p
    change [false,true,answer p.val.1]=next (S:=S) (answer:=answer) p.val
    simp only [next,last_ p,if_true,done_]
  · apply (((bare.reindex Subtype.val).tag false).tag false |>.tag true).congr
    intro p
    change start (S p.val.1 (p.val.2.val+1))=next (S:=S) (answer:=answer) p.val
    rw [next,if_neg (of_decide_eq_false p.property)]
structure Partial (B:Bank A T S answer) where
  v:Visit T
  used:List Files.Word
  todo:List Files.Word
  original:B.queries v=used++todo
structure Pending (B:Bank A T S answer) where
  v:Visit T
  used:List Files.Word
  q:Files.Word
  todo:List Files.Word
  original:B.queries v=used++q::todo
namespace Partial
variable {B}
def data (r:Partial B):Files.Word:=pair (TraceClock.from_ T S r.v) (pair (records r.todo) (r.used.map A))
def waiting (r:Partial B):Files.Word:=false::false::true::r.data
def dispatch (r:Partial B):Files.Word:=if r.todo=[] then next (S:=S) (answer:=answer) r.v else r.waiting
theorem records_empty (ls:List Files.Word):(records ls).length=0 ↔ ls=[]:=by
  cases ls with
  | nil=>simp [records]
  | cons q rest=>
    change (record q++records rest).length=0 ↔ _=_
    simp [record]
theorem dispatch_file (B:Bank A T S answer):Prints (data (B:=B)) dispatch:=by
  let s:=data (B:=B)
  let empty:=fun p:Partial B=>decide (p.todo=[])
  have cnt:Num s (fun p=>(records p.todo).length):=(copy s).second.first.length_
  have real:Flag s empty:=by
    apply (Capped.totalize (equals cnt.computes (const s 0))).congr
    intro p
    change [decide ((records p.todo).length=0)]=[decide (p.todo=[])]
    apply congrArg (fun t:Bool=>[t])
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using records_empty p.todo
  apply chooseOn s dispatch empty real
  · let D:={p:Partial B//empty p=true}
    have ended (w:D):w.1.todo=[]:=of_decide_eq_true w.property
    have sequence (w:D):(w.1.used.map A)=(B.queries w.1.v).map A:=by
      rw [w.1.original,ended,List.append_nil]
    let old:Prints (s∘Subtype.val (p:=fun p=>empty p=true)) (fun w:D=>TraceClock.from_ T S w.1.v):=(copy _).first
    let reply:Prints (s∘Subtype.val (p:=fun p=>empty p=true)) (fun w:D=>(B.queries w.1.v).map A):=
      (copy _).second.second.congr sequence
    have suffix_ := (old.both reply).then_ (B.finish.reindex (fun w:D=>w.1.v))
    apply (suffix_.then_ ((next_file B).reindex (fun w:D=>w.1.v))).congr
    intro w
    change next (S:=S) (answer:=answer) w.val.v=dispatch w.val
    rw [dispatch,if_pos (ended w)]
  · apply (((copy (s∘Subtype.val (p:=fun p=>empty p=false))).tag true).tag false |>.tag false).congr
    intro w
    change w.val.waiting=dispatch w.val
    rw [dispatch,if_neg (of_decide_eq_false w.property)]
end Partial
namespace Pending
variable {B}
def prior (z:Pending B):Partial B:=⟨z.v,z.used,z.q::z.todo,z.original⟩
def later (z:Pending B):Partial B:=⟨z.v,z.used++[z.q],z.todo,by simpa only [List.append_assoc,List.singleton_append] using z.original⟩
def returned (z:Pending B):Files.Word:=true::A z.q::true::z.prior.data
def firstSpan (z:Pending B):RecordHead.Entry:=(z.q,records z.todo)
theorem available (z:Pending B):records z.prior.todo=RecordHead.source z.firstSpan:=rfl
theorem send_file (B:Bank A T S answer):Prints (fun z:Pending B=>z.prior.waiting) Pending.q:=by
  let plain:=fun z:Pending B=>z.prior.data
  have file:Prints (fun z:Pending B=>z.prior.waiting) plain:=
    (dropOne (fun _=>false) _).then_ ((dropOne (fun _=>false) _).then_ (dropOne (fun _=>true) plain))
  exact file.second.first.then_ (RecordHead.head_file.reindex firstSpan)
theorem resume_file (B:Bank A T S answer):Prints (returned (B:=B)) (fun w=>w.later.dispatch):=by
  let src:=returned (B:=B)
  let old:=fun w:Pending B=>w.prior.data
  have first_:Prints src (fun w=>A w.q::true::old w):=dropOne (fun _=>true) _
  have bit_:Prints src (fun w=>[A w.q]):=first_.then_ (head _ _)
  have raw:Prints src old:=first_.then_ ((dropOne _ _).then_ (dropOne (fun _=>true) old))
  have rest:=raw.second.first.then_ (RecordHead.tail_file.reindex firstSpan)
  have reply:Prints src (fun w=>w.later.used.map A):=by
    apply (raw.second.second.append bit_).congr
    intro w
    change w.prior.used.map A++[A w.q]=(w.used++[w.q]).map A
    simp only [prior,List.map_append,List.map_cons,List.map_nil]
  exact (raw.first.both (rest.both reply)).then_ ((Partial.dispatch_file B).reindex later)
end Pending
def firstBatch (v:Visit T):Partial B:=⟨v,[],B.queries v,rfl⟩
def initial_ (v:Visit T):Files.Word:=start (S v.1 v.2.val)
theorem begin_file:Prints (initial_ (S:=S)) (fun v=>(firstBatch B v).dispatch):=by
  let s:=initial_ (T:=T) (S:=S)
  have body:Prints s (fun v:Visit T=>S v.1 v.2.val):=
    (dropOne (fun _=>true) _).then_ ((dropOne (fun _=>false) _).then_ (dropOne (fun _=>false) _))
  have old:Prints s (TraceClock.from_ T S):=body.tag false
  have queries:=old.then_ B.prepare
  exact (old.both (queries.both (constant s []))).then_ ((Partial.dispatch_file B).reindex (firstBatch B))
end Paper7.OrdinaryMenuPublic.OraclePost
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.Partial.dispatch_file
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.Pending.resume_file
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.begin_file
