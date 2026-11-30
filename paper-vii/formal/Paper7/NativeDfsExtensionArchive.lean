import Paper7.NativeDfsExtensionDispatch
import Paper7.NativeDfsFileForward
/-! The sparse creation directory supplies the recorded depth and
owner number. Resolve that key in the actual retained archive, move
the saved kind to the control cell, and invoke its one bit-file
evaluator, retaining the input field width and both coefficient axes. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Local
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.LocalCall CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def metadata:Job→Metadata:=Sum.elim CreatedEntry.metadata CreatedEntry.metadata
def kind:Job→Bool:=Sum.elim (fun _=>false) (fun _=>true)

theorem direct (z:Job):source z=(metadata z).file (kind z):=by cases z <;>rfl

structure Lookup where
  site:Job
  owner:Archive.Address
  key:owner.frame owner.depth=kind site::(metadata site).record
  live:owner.work=(metadata site).work
  name:CircuitEncoding.Code.field owner.width owner.vertex=(metadata site).id
  spins:owner.spins=(metadata site).ports

def Lookup.source (j:Lookup):List Bool:=j.owner.source

theorem lookup:Prints Lookup.source (fun j=>source j.site):=by
  let m:=fun j:Lookup=>metadata j.site
  have parts:Prints Lookup.source (fun j=>pair (kind j.site::(m j).record) (m j).fields):=by
    apply (Archive.accessed.reindex Lookup.owner).congr;intro j
    simp only [Function.comp_apply,Archive.Address.out,j.key,j.live,j.name,j.spins,m,Metadata.fields]
  apply (parts.then_ (Archive.movedTag (fun j:Lookup=>kind j.site) (fun j=>(m j).record) (fun j=>(m j).fields))).congr
  exact fun j=>(direct j.site).symm

theorem archived (D:Decider) (d:Fin D.k) (R:Decider) (r:Fin R.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(j:Lookup) (t W:ℕ),called D d R r t W j.site→
    let P:=C*(j.source.length+(source j.site).length+(returned j.site).length+1)^e
    ∃u≤P+t,FileCall.Returns Z o (Fields.word j.source) (Fields.word (result j.site)) u (P+W):=by
  obtain ⟨F,f,B,b,run_⟩:=dispatcher D d R r
  obtain ⟨Z,o,A,k,before⟩:=forward lookup F f
  have q:PolyBound (fun n=>A*(n+1)^k+1+B*(n+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,poly⟩:=q;refine ⟨Z,o,C,e,?_⟩;intro j t W done_
  let s:=j.source.length;let l:=(source j.site).length+(returned j.site).length
  let n:=s+((source j.site).length)+(returned j.site).length;let P:=C*(n+1)^e
  obtain ⟨v,hv,rep⟩:=run_ j.site t W done_
  obtain ⟨u,hu,out⟩:=before j _ v _ rep
  have one:s≤n:=by dsimp only [n];omega
  have two:l≤n:=by dsimp only [l,n];omega
  have first:A*(s+1)^k≤A*(n+1)^k:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right one 1) _)
  have second:B*(l+1)^b≤B*(n+1)^b:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right two 1) _)
  have cap:A*(n+1)^k+1+B*(n+1)^b≤P:=poly n
  change v≤B*(l+1)^b+t at hv;change u≤A*(s+1)^k+1+v at hu
  refine ⟨u,by change u≤P+t;omega,space_mono out ?_⟩
  change max (A*(s+1)^k) (B*(l+1)^b+W)≤P+W;omega
end Paper7.NativeDfsExtension.Local
#print axioms Paper7.NativeDfsExtension.Local.archived
