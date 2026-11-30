import Paper7.NativeDfsExtensionLocal
import Paper7.NativeDfsBranchExecution
/-! One actual machine handles both kinds of retained vertex. Its
first transition reads the tag that was recovered from the original
creation frame. Only the observed branch performs its genuine call. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Local
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.LocalCall
open CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages

abbrev Job:=CreatedEntry⊕CreatedEntry
def source:Job→List Bool:=Sum.elim (fun x=>x.metadata.file false) (fun x=>x.metadata.file true)
def result:Job→List Bool:=Sum.elim CreatedEntry.result CreatedEntry.result
def returned:Job→List Bool:=Sum.elim CreatedEntry.answer CreatedEntry.answer
def called (D:Decider) (d:Fin D.k) (R:Decider) (r:Fin R.k) (t W:ℕ):Job→Prop:=
  Sum.elim (fun x=>FileCall.Returns D d (Fields.word x.metadata.request) (Fields.word x.answer) t W)
    (fun x=>FileCall.Returns R r (Fields.word x.metadata.request) (Fields.word x.answer) t W)

theorem dispatcher (D:Decider) (d:Fin D.k) (R:Decider) (r:Fin R.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C k:ℕ,∀(x:Job) (t W:ℕ),called D d R r t W x→
    let P:=C*((source x).length+(returned x).length+1)^k
    ∃u≤P+t,FileCall.Returns Z o (Fields.word (source x)) (Fields.word (result x)) u (P+W):=by
  obtain ⟨L,l,A,i,left⟩:=root_full D d;obtain ⟨Q,q,B,j,right⟩:=created R r
  have poly_:PolyBound (fun n=>A*(n+1)^i+B*(n+1)^j+3*n+7):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,k,poly⟩:=poly_;refine ⟨Choice.program L l Q q,Choice.output L l Q q,C,k,?_⟩
  intro x t W hit;let n:=(source x).length+(returned x).length;let P:=C*(n+1)^k;let I:=Fields.word (source x);let O:=Fields.word (result x)
  have pay:A*(n+1)^i+B*(n+1)^j+3*n+7≤P:=poly n
  have head_:I.1≤n:=Nat.le_add_right ..
  obtain ⟨s,hs,takes⟩:∃s≤A*(n+1)^i+B*(n+1)^j+t,if Choice.Ports.observed I then
      FileCall.Returns Q q I O s (P+W) else FileCall.Returns L l I O s (P+W):=by
    cases x with
    | inl a=>
      rw [show Choice.Ports.observed I=false from Choice.observed_bit ..];change ∃s≤_,FileCall.Returns L l I O s (P+W)
      obtain ⟨s,hs,actual⟩:=left a t W hit
      change s≤A*(n+1)^i+t at hs
      exact ⟨s,by omega,space_mono actual (show A*(n+1)^i+W≤P+W by omega)⟩
    | inr a=>
      rw [show Choice.Ports.observed I=true from Choice.observed_bit ..];change ∃s≤_,FileCall.Returns Q q I O s (P+W)
      obtain ⟨s,hs,actual⟩:=right a t W hit
      change s≤B*(n+1)^j+t at hs
      exact ⟨s,by omega,space_mono actual (show B*(n+1)^j+W≤P+W by omega)⟩
  obtain ⟨u,hu,actual⟩:=Choice.selected L l Q q I O s (P+W) takes
  change ∃u≤P+t,FileCall.Returns _ _ I O u (P+W)
  exact ⟨u,by omega,space_mono actual (by omega)⟩
end Paper7.NativeDfsExtension.Local
#print axioms Paper7.NativeDfsExtension.Local.dispatcher
