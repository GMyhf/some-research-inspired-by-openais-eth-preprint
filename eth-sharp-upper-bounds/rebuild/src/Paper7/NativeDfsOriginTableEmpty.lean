import Paper7.NativeDfsOriginTableLoop
import Paper7.NativeDfsFileForward
import Paper7.NativeDfsBranchExecution

/-! The same pure row-fold machine handles an actually empty table
without evaluating any row. Its selector is read from the real
remaining-record file. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.Table
open NativeBinary FinitePrecision PermissionCoordinateInput NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages

structure Job where
  parent:Parent
  entries:List (Entry parent)
  initial:ℕ→FinitePrecision.Word (parent.B+parent.p)
def Job.source (a:Job):List Bool:=state a.entries a.initial
def Job.output (a:Job):List Bool:=words (a.parent.B+a.parent.p) a.parent.C (fold a.entries a.initial)

theorem marked:Prints Job.source (fun a=>decide (a.entries.length=0)::a.source):=by
  have all_:=copy Job.source
  have flag:=all_.first.ifEmpty (constant Job.source [true]) (constant Job.source [false])
  apply (flag.append all_).congr
  intro a
  simp only [record_empty]
  by_cases h:a.entries.length=0 <;> simp [h]

theorem emptyResult:Prints (fun a:Job=>true::a.source)
    (fun a=>words (a.parent.B+a.parent.p) a.parent.C a.initial):=
  (dropOne (fun _:Job=>true) Job.source).second

theorem any:∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀a:Job,
    let P:=C*(a.source.length+1)^e
    ∃u≤P,FileCall.Returns Z o (Fields.word a.source) (Fields.word a.output) u P:=by
  obtain ⟨L,l,A,a,nonempty⟩:=positive
  obtain ⟨Left_,li,B,b,left⟩:=forward (dropOne (fun _:Job=>false) Job.source) L l
  obtain ⟨Right_,ri,H,h,right⟩:=emptyResult.returns
  let D:=Choice.program Left_ li Right_ ri
  let d:=Choice.output Left_ li Right_ ri
  obtain ⟨Z,o,K,k,before⟩:=forward marked D d
  have fee:PolyBound (fun n=>A*(n+1)^a+B*(n+2)^b+H*(n+2)^h+K*(n+1)^k+6*n+20):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=fee
  refine ⟨Z,o,C,e,?_⟩
  intro v
  let n:=v.source.length
  let P:=A*(n+1)^a
  let Q:=B*(n+2)^b
  let R:=H*(n+2)^h
  let S:=K*(n+1)^k
  let mark:=decide (v.entries.length=0)
  let x:=Fields.word (mark::v.source)
  let y:=Fields.word v.output
  have length_:x.1=n+1:=rfl
  obtain ⟨t,ht,valid⟩:∃t≤P+Q+R+1,if Choice.Ports.observed x then
      FileCall.Returns Right_ ri x y t (P+Q+R) else FileCall.Returns Left_ li x y t (P+Q+R):=by
    rw [show Choice.Ports.observed x=mark from Choice.observed_bit ..]
    by_cases empty_:v.entries.length=0
    · have yes:mark=true:=decide_eq_true empty_
      rw [yes]
      change ∃t≤_,FileCall.Returns Right_ ri x y t (P+Q+R)
      obtain ⟨t,ht,run_⟩:=right v
      have nil_:v.entries=[]:=List.length_eq_zero_iff.mp empty_
      have target:y=Fields.word (words (v.parent.B+v.parent.p) v.parent.C v.initial):=by
        simp only [y,Job.output,nil_,fold,List.foldl_nil]
      have returned:FileCall.Returns Right_ ri x y t t:=by rw [target];simpa only [x,yes] using run_
      have cap:t≤R:=ht
      exact ⟨t,by omega,space_mono returned (by omega)⟩
    · have no:mark=false:=decide_eq_false empty_
      rw [no]
      change ∃t≤_,FileCall.Returns Left_ li x y t (P+Q+R)
      obtain ⟨t,ht,run_⟩:=nonempty v.parent v.entries v.initial (Nat.pos_of_ne_zero empty_)
      obtain ⟨u,hu,done_⟩:=left v y t P run_
      have ret:FileCall.Returns Left_ li x y u (max Q P):=by simpa only [x,no] using done_
      change t≤P at ht
      change u≤Q+1+t at hu
      exact ⟨u,by omega,space_mono ret (by omega)⟩
  obtain ⟨u,hu,branch⟩:=Choice.selected Left_ li Right_ ri x y t (P+Q+R) valid
  obtain ⟨s,hs,run_⟩:=before v y u _ branch
  have total:P+Q+R+S+6*n+20≤C*(n+1)^e:=pay n
  have time_:s≤S+1+u:=hs
  have step_:u≤3*(n+1)+7+t:=hu
  refine ⟨s,by change s≤C*(n+1)^e;omega,space_mono run_ ?_⟩
  change max S (max (3*(n+1)+5) (P+Q+R))≤C*(n+1)^e
  omega

end Paper7.NativeDfsOrigin.Table
#print axioms Paper7.NativeDfsOrigin.Table.any
