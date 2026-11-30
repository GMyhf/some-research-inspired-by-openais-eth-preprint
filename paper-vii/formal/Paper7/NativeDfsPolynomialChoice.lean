import Paper7.NativeDfsPolynomialFiles
import Paper7.NativeDfsBranchExecution
import Paper7.NativeDfsFileOperations

/-! A physically printed Boolean flag selects one real ordinary
callee. Only the chosen branch's typed-source premise is required. -/
noncomputable section
namespace Paper7.NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl

theorem Computes.source_congr {α:Type u} {src other out:α→Word} (h:Computes src out) (eq:∀x,src x=other x):
    Computes other out:=by
  have same:src=other:=funext eq
  rwa [←same]

theorem Computes.partition {α:Type u} {L:Type v} {R:Type w} (src out:α→Word) (mark:α→Bool)
    (flag:Prints src (fun x=>[mark x])) (l:L→α) (r:R→α)
    (left:Computes (src∘l) (out∘l)) (right:Computes (src∘r) (out∘r))
    (cover:∀x,(∃a,x=l a ∧ mark x=false) ∨ ∃a,x=r a ∧ mark x=true):Computes src out:=by
  have lp:Computes (fun x:L=>false::src (l x)) (out∘l):=
    (dropOne (fun _:L=>false) (src∘l)).computes.then_ left
  have rp:Computes (fun x:R=>true::src (r x)) (out∘r):=
    (dropOne (fun _:R=>true) (src∘r)).computes.then_ right
  obtain ⟨D,d,A,a,lf⟩:=lp
  obtain ⟨E,e,B,b,rf⟩:=rp
  let tagged:=fun x=>mark x::src x
  have fee:PolyBound (fun n=>3*n+7+A*(n+1)^a+B*(n+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,pay⟩:=fee
  have selected:Computes tagged out:=by
    refine ⟨Choice.program D d E e,Choice.output D d E e,C,c,?_⟩
    intro x
    let n:=(tagged x).length
    let P:=A*(n+1)^a+B*(n+1)^b
    have run_:∃t≤P,if Choice.Ports.observed (Fields.word (tagged x)) then
        FileCall.Returns E e (Fields.word (tagged x)) (Fields.word (out x)) t P
      else FileCall.Returns D d (Fields.word (tagged x)) (Fields.word (out x)) t P:=by
      rw [show Choice.Ports.observed (Fields.word (tagged x))=mark x from Choice.observed_bit ..]
      rcases cover x with ⟨i,rfl,no⟩|⟨i,rfl,yes⟩
      · rw [no]
        obtain ⟨t,ht,ok⟩:=lf i
        have size:(false::src (l i)).length=n:=rfl
        have cost:A*((false::src (l i)).length+1)^a≤P:=by rw [size];exact Nat.le_add_right ..
        exact ⟨t,ht.trans cost,by simpa only [tagged,no] using space_mono ok cost⟩
      · rw [yes]
        obtain ⟨t,ht,ok⟩:=rf i
        have size:(true::src (r i)).length=n:=rfl
        have cost:B*((true::src (r i)).length+1)^b≤P:=by rw [size];exact Nat.le_add_left ..
        exact ⟨t,ht.trans cost,by simpa only [tagged,yes] using space_mono ok cost⟩
    obtain ⟨t,ht,ok⟩:=run_
    obtain ⟨z,hz,done_⟩:=Choice.selected D d E e (Fields.word (tagged x)) (Fields.word (out x)) t P ok
    have cost:3*n+7+P≤C*(n+1)^c:=by
      simpa only [P,Nat.add_assoc] using pay n
    refine ⟨z,?_,space_mono done_ ?_⟩
    · change z≤C*(n+1)^c
      change z≤3*n+7+t at hz
      omega
    · change max (3*n+5) P≤C*(n+1)^c
      omega
  have prefixed:Prints src tagged:=flag.append (copy src)
  exact prefixed.computes.then_ selected

end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.Computes.partition
