import Paper7.NormalBarrierTracePhysicalClock
import Paper7.NativeDfsPolynomialChoice
/-! Runtime selection on a printed bit. The multiplicative search charge
belongs only to time; each chosen physical machine keeps its own space. -/
noncomputable section
namespace Paper7.NormalBarrier.TraceClock
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl

theorem before {α:Type} {a m z:α→Word} {f:α→ℕ} (pos:∀x,0<f x)
    (first:Computes a m) (last:Runs m z f):Runs a z f:=by
  obtain ⟨D,o,A,i,go⟩:=first
  obtain ⟨E,e,B,j,finish⟩:=last
  have fee:PolyBound (fun n=>A*(n+1)^i+1+B*(n+A*(n+1)^i+1)^j):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,bill⟩:=fee;refine ⟨call D o E,Preparation.slot o e,C,c,?_⟩;intro x
  let n:=(a x).length;let P:=A*(n+1)^i;let Q:=B*((m x).length+1)^j
  obtain ⟨t,ht,one⟩:=go x
  obtain ⟨u,hu,two⟩:=finish x
  obtain ⟨v,hv,done_⟩:=FileCall.executed D o E e _ _ _ t u P Q one two
  have small:(m x).length≤n+P:=(returned_length one).trans (Nat.add_le_add_left ht _)
  have room:P+1+Q≤C*(n+1)^c:=(Nat.add_le_add_left (Nat.mul_le_mul_left B
    (Nat.pow_le_pow_left (Nat.succ_le_succ small) j)) _).trans (bill n)
  have val:v≤f x*(C*(n+1)^c):=calc
    v≤t+1+u:=hv
    _≤f x*(P+1)+f x*Q:=Nat.add_le_add ((Nat.succ_le_succ ht).trans (Nat.le_mul_of_pos_left _ (pos x))) hu
    _≤f x*(C*(n+1)^c):=by rw [←Nat.mul_add];exact Nat.mul_le_mul_left _ room
  exact ⟨v,val,space_mono done_ (show max P Q≤C*(n+1)^c by omega)⟩

theorem partition {α L R:Type} (src out:α→Word) (mark:α→Bool) (f:α→ℕ) (pos:∀x,0<f x)
    (flag:Prints src (fun x=>[mark x])) (l:L→α) (r:R→α)
    (left:Runs (src∘l) (out∘l) (f∘l)) (right:Runs (src∘r) (out∘r) (f∘r))
    (cover:∀x,(∃a,x=l a ∧ mark x=false) ∨ ∃a,x=r a ∧ mark x=true):Runs src out f:=by
  obtain ⟨D,d,A,a,lf⟩:=before (fun x=>pos (l x)) (dropOne (fun _:L=>false) (src∘l)).computes left
  obtain ⟨E,e,B,b,rf⟩:=before (fun x=>pos (r x)) (dropOne (fun _:R=>true) (src∘r)).computes right
  let tagged:=fun x=>mark x::src x
  have fee:PolyBound (fun n=>3*n+7+(A*(n+1)^a+B*(n+1)^b)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,pay⟩:=fee
  have select_:Runs tagged out f:=by
    refine ⟨Choice.program D d E e,Choice.output D d E e,C,c,?_⟩;intro x
    let n:=(tagged x).length;let P:=A*(n+1)^a+B*(n+1)^b
    have run_:∃t≤f x*P,if Choice.Ports.observed (Fields.word (tagged x)) then
        FileCall.Returns E e (Fields.word (tagged x)) (Fields.word (out x)) t P
      else FileCall.Returns D d (Fields.word (tagged x)) (Fields.word (out x)) t P:=by
      rw [show Choice.Ports.observed (Fields.word (tagged x))=mark x from Choice.observed_bit ..]
      rcases cover x with ⟨i,rfl,no⟩|⟨i,rfl,yes⟩
      · rw [no];obtain ⟨t,ht,ok⟩:=lf i
        have cost:A*((false::src (l i)).length+1)^a≤P:=by change A*(n+1)^a≤_;exact Nat.le_add_right .. 
        exact ⟨t,ht.trans (Nat.mul_le_mul_left _ cost),by simpa only [tagged,no] using space_mono ok cost⟩
      · rw [yes];obtain ⟨t,ht,ok⟩:=rf i
        have cost:B*((true::src (r i)).length+1)^b≤P:=by change B*(n+1)^b≤_;exact Nat.le_add_left .. 
        exact ⟨t,ht.trans (Nat.mul_le_mul_left _ cost),by simpa only [tagged,yes] using space_mono ok cost⟩
    obtain ⟨t,ht,ok⟩:=run_
    obtain ⟨z,hz,done_⟩:=Choice.selected D d E e (Fields.word (tagged x)) (Fields.word (out x)) t P ok
    have cost:3*n+7+P≤C*(n+1)^c:=pay n
    have charged:z≤f x*(C*(n+1)^c):=calc
      z≤3*n+7+t:=hz
      _≤f x*(3*n+7)+f x*P:=Nat.add_le_add (Nat.le_mul_of_pos_left _ (pos x)) ht
      _≤f x*(C*(n+1)^c):=by rw [←Nat.mul_add];exact Nat.mul_le_mul_left _ cost
    exact ⟨z,charged,space_mono done_ (show max (3*n+5) P≤C*(n+1)^c by omega)⟩
  exact before pos (flag.append (copy src)).computes select_
end Paper7.NormalBarrier.TraceClock
#print axioms Paper7.NormalBarrier.TraceClock.before
#print axioms Paper7.NormalBarrier.TraceClock.partition

