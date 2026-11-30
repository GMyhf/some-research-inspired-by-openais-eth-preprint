import Paper7.NormalBarrierQuotientPairLong
import Paper7.NormalBarrierTracePhysicalChoice

/-! A fixed ordinary conditional dispatches on a genuine short flag
while preserving the individual time and space factors of either
branch. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.ScaledRounds
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl
theorem partition {α L R:Type} (src out:α→Word) (mark:α→Bool) (f W:α→ℕ) (pos:∀x,0<f x) (room:∀x,0<W x)
    (flag:Prints src (fun x=>[mark x])) (l:L→α) (r:R→α)
    (left:Runs (src∘l) (out∘l) (f∘l) (W∘l)) (right:Runs (src∘r) (out∘r) (f∘r) (W∘r))
    (cover:∀x,(∃a,x=l a ∧ mark x=false) ∨ ∃a,x=r a ∧ mark x=true):Runs src out f W:=by
  obtain ⟨D,d,A,a,lf⟩:=before_poly (dropOne (fun _:L=>false) (src∘l)).computes left (fun x=>pos (l x)) (fun x=>room (l x))
  obtain ⟨E,e,B,b,rf⟩:=before_poly (dropOne (fun _:R=>true) (src∘r)).computes right (fun x=>pos (r x)) (fun x=>room (r x))
  let tagged:=fun x=>mark x::src x
  have fee:PolyBound (fun n=>3*n+7+(A*(n+1)^a+B*(n+1)^b)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,pay⟩:=fee
  have select_:Runs tagged out f W:=by
    refine ⟨Choice.program D d E e,Choice.output D d E e,C,c,?_⟩;intro x
    let n:=(tagged x).length;let P:=A*(n+1)^a+B*(n+1)^b
    have run_:∃t≤f x*P,if Choice.Ports.observed (Fields.word (tagged x)) then
        FileCall.Returns E e (Fields.word (tagged x)) (Fields.word (out x)) t (W x*P)
      else FileCall.Returns D d (Fields.word (tagged x)) (Fields.word (out x)) t (W x*P):=by
      rw [show Choice.Ports.observed (Fields.word (tagged x))=mark x from Choice.observed_bit ..]
      rcases cover x with ⟨i,rfl,no⟩|⟨i,rfl,yes⟩
      · rw [no];obtain ⟨t,ht,ok⟩:=lf i
        have cost:A*((false::src (l i)).length+1)^a≤P:=by change A*(n+1)^a≤_;exact Nat.le_add_right .. 
        exact ⟨t,ht.trans (Nat.mul_le_mul_left _ cost),by simpa only [tagged,no] using space_mono ok (Nat.mul_le_mul_left _ cost)⟩
      · rw [yes];obtain ⟨t,ht,ok⟩:=rf i
        have cost:B*((true::src (r i)).length+1)^b≤P:=by change B*(n+1)^b≤_;exact Nat.le_add_left .. 
        exact ⟨t,ht.trans (Nat.mul_le_mul_left _ cost),by simpa only [tagged,yes] using space_mono ok (Nat.mul_le_mul_left _ cost)⟩
    obtain ⟨t,ht,ok⟩:=run_
    obtain ⟨z,hz,done_⟩:=Choice.selected D d E e (Fields.word (tagged x)) (Fields.word (out x)) t (W x*P) ok
    have cost:3*n+7+P≤C*(n+1)^c:=pay n
    have charged:z≤f x*(C*(n+1)^c):=calc
      z≤3*n+7+t:=hz
      _≤f x*(3*n+7)+f x*P:=Nat.add_le_add (Nat.le_mul_of_pos_left _ (pos x)) ht
      _≤f x*(C*(n+1)^c):=by rw [←Nat.mul_add];exact Nat.mul_le_mul_left _ cost
    have base:3*n+5≤W x*(C*(n+1)^c) := (show 3*n+5≤C*(n+1)^c by omega).trans (Nat.le_mul_of_pos_left _ (room x))
    exact ⟨z,charged,space_mono done_ (max_le base (Nat.mul_le_mul_left _ (show P≤C*(n+1)^c by omega)))⟩
  exact before_poly (flag.append (copy src)).computes select_ pos room
end Paper7.NormalBarrier.QuotientRecovery.ScaledRounds
#print axioms Paper7.NormalBarrier.QuotientRecovery.ScaledRounds.partition
