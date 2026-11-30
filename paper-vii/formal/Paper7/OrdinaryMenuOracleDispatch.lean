import Paper7.OrdinaryMenuOraclePostFiles
import Paper7.NativeDfsFilePartition

/-! One ordinary transducer handles all three physical message kinds.
Its two decisions read actual data bits of the sole input word. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OraclePost
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
variable {U:Type} {A:Files.Word→Bool} {T:U→ℕ} {S:U→ℕ→Files.Word} {answer:U→Bool}
variable (B:Bank A T S answer)

abbrev LocalCases:=Visit T⊕Pending B
abbrev Cases:=Pending B⊕LocalCases B
def localSource:LocalCases B→Files.Word:=Sum.elim (initial_ (T:=T) (S:=S)) Pending.returned
def localResult:LocalCases B→Files.Word:=Sum.elim (fun v=>(firstBatch B v).dispatch) (fun p=>p.later.dispatch)
def workSource:Cases B→Files.Word:=Sum.elim (fun p=>p.prior.waiting) (localSource B)
def workResult:Cases B→Files.Word:=Sum.elim Pending.q (localResult B)
private theorem kind (p:LocalCases B):
    ((localSource B p)[2]?).getD false=Sum.elim (fun _=>false) (fun _=>true) p:=by
  cases p <;> rfl
private theorem submitKind (p:Cases B):
    ((workSource B p)[0]?).getD false=Sum.elim (fun _=>false) (fun _=>true) p:=by
  cases p with
  | inl p=>rfl
  | inr p=>cases p <;>rfl

theorem local_file:Prints (localSource B) (localResult B):=by
  let mark:LocalCases B→Bool:=Sum.elim (fun _=>false) (fun _=>true)
  have flag:Prints (localSource B) (fun p=>[mark p]):=by
    have idx:RecordHead.Num (localSource B) (fun _=>2):=constant _ [true,true]
    exact (RecordHead.at_bit (copy _) idx).congr (fun p=>congrArg (fun v=>[v]) (kind B p))
  apply partition (localSource B) (localResult B) mark flag Sum.inl Sum.inr (begin_file B) (Pending.resume_file B)
  rintro (v|p)
  · exact Or.inl ⟨v,rfl,rfl⟩
  · exact Or.inr ⟨p,rfl,rfl⟩

theorem one_file:Prints (workSource B) (workResult B):=by
  let mark:Cases B→Bool:=Sum.elim (fun _=>false) (fun _=>true)
  have flag:Prints (workSource B) (fun p=>[mark p]):=by
    have idx:RecordHead.Num (workSource B) (fun _=>0):=constant _ []
    exact (RecordHead.at_bit (copy _) idx).congr (fun p=>congrArg (fun v=>[v]) (submitKind B p))
  apply partition (workSource B) (workResult B) mark flag Sum.inl Sum.inr (Pending.send_file B) (local_file B)
  rintro (p|v)
  · exact Or.inl ⟨p,rfl,rfl⟩
  · exact Or.inr ⟨v,rfl,rfl⟩
end Paper7.OrdinaryMenuPublic.OraclePost
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.one_file
