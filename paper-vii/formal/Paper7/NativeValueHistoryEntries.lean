import Paper7.NativeValueQueryLists
import Paper7.NativeValueTotalFile
import Paper7.NativeDfsVertexExecution

/-! One fixed nonadaptive answer plan for every original or inherited
vertex at every legal descendant. The source is the real owner query,
with compressed spins and original archive. Only the original table
reader is an argument; packet entries always use their recorded birth. -/
noncomputable section
namespace Paper7.NativeValueOracle.Archived
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.LocalCall
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages

variable {α:Type} (v:α→Read)
abbrev Root:= {a:α//(v a).site=.original}
abbrev Created:={z:α×Ticket//(v z.1).site=.packet z.2}
def rootJob (z:Root v):RootEntry:=(v z.val).rootJob z.property
def named (s:Created v):Named:=
  let a:=v s.val.1
  ⟨a.packet s.val.2 s.property,a.bs,a.r.node.p,a.packet_width s.val.2 s.property,a.port_count s.val.2 s.property⟩

def query (z:Root v⊕Created v):Read:=Sum.elim (fun s=>v s.val) (fun s=>v s.val.1) z
def reference (z:Root v⊕Created v):Lookup:=Sum.elim
    (fun s:Root v=>(v s.val).rootLookup s.property)
    (fun s:Created v=>(v s.val.1).packetLookup s.val.2 s.property) z

def classify (a:α):Root v⊕Created v:=match h:(v a).site with
  | .original=>.inl ⟨a,h⟩
  | .packet z=>.inr ⟨(a,z),h⟩

theorem classified (a:α):query v (classify v a)=v a:=by unfold classify;split <;>rfl

abbrev OriginalComputes:=Computes (fun a:Root v=>(rootJob v a).metadata.request) (fun a=>(rootJob v a).answer)

theorem original_file (h:OriginalComputes v):Computes (fun a:Root v=>(rootJob v a).metadata.file false) (fun a=>(rootJob v a).result):=by
  let j:=rootJob v
  let m:=fun a:Root v=>(j a).metadata
  have req:=((prepared false).reindex m).computes.then_ h
  obtain ⟨D,o,F,C,k,clock,words_⟩:=RootWord.ordinary
  have suffix:Prints (fun a:Root v=>pair (j a).answer ((m a).file false)) (fun a=>(j a).result):=
    (convertInput false m (fun a=>(j a).answer)).raw clock (fun a=>words_ (j a).f (j a).monic (j a).n
      (j a).deg (j a).p (j a).w (j a).ell (j a).coefficients (j a).fits)
  exact req.concurrent.then_ suffix.computes

theorem vertex (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:OriginalComputes v):
    OneRound (CountBits.oracle O) (fun a=>(v a).q.word) (fun a=>(v a).display):=by
  let L:=Root v;let R:=Created v
  let l:=fun a:L=>(rootJob v a).metadata
  let r:=fun a:R=>(named v a).job.metadata
  let tail_:=fun m:Metadata=>pair m.record m.fields
  let src:=Sum.elim (fun a:L=>(l a).file false) (fun a:R=>(r a).file true)
  let out:=Sum.elim (fun a:L=>(rootJob v a).result) (fun a:R=>(named v a).job.result)
  have left:=OneRound.ordinary O std (original_file v roots)
  have right:OneRound (CountBits.oracle O) (fun a:R=>(r a).file true) (fun a=>(named v a).job.result):=
    (named_questions O std).reindex (named v)
  have joint:OneRound (CountBits.oracle O) src out:=OneRound.tagged (tail_∘l) (tail_∘r) _ _ left right
  have ready:Computes (fun a:L⊕R=>(query v a).q.word) src:=by
    apply ((LocalCall.lookup.computes.reindex (reference v)).source_congr ?_).congr
    · intro a;cases a <;>rfl
    · intro a;cases a <;>exact address_file ..
  have actual:OneRound (CountBits.oracle O) (fun a:L⊕R=>(query v a).q.word) (fun a=>(query v a).display):=by
    apply (OneRound.before ready joint).congr
    intro a;cases a with
    | inl s=>exact (v s.val).root_value s.property
    | inr s=>exact (v s.val.1).packet_value s.val.2 s.property
  have full:=actual.reindex (classify v)
  simpa only [Function.comp_def,classified] using full

theorem owner (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:OriginalComputes v):
    OneRound (CountBits.oracle O) (fun a=>(v a).q.source) (fun a=>(v a).display):=
  OneRound.before (OwnerFile.request.computes.reindex (fun a=>(v a).q)) (vertex v O std roots)

end Paper7.NativeValueOracle.Archived
#print axioms Paper7.NativeValueOracle.Archived.owner
