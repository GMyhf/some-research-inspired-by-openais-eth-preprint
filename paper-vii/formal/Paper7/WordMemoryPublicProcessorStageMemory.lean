import Paper7.WordMemoryPublicProcessorRead

/-! A real clock step leaves every original stage gate at its original local
number, followed by the posted request pins and the successor registers.
The auxiliary bits read before sorting are these same stored cells. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
open GateClauses Arithmetic MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open Bitonic.PublicAIG.Render (offset)

theorem store_gate {I O : Type} (c : Block I O) (n : ℕ) (pick : Fin n → O)
    (p : I → Sig) (base : ℕ) (fit:∀i,(p i).cell<base) (m : ℤ → Bool) (a : Aux c):
    rows 0 m (lower (Static.store c n pick) p base).body (base+(numbered c a).val:ℕ)=
      gateValues c (fun i=>sample m (p i)) a:=by
  let F:=lower c p base
  let u:=base+c.gates
  let G:=lower (Static.pins n pick) F.out u
  change rows 0 m (F.body++G.body) _=_
  rw [rows_append]
  have below:base+(numbered c a).val<u:=Nat.add_lt_add_left (numbered c a).isLt base
  have past:=(correct (Static.pins n pick) F.out u (correct c p base fit).outputs).above
  exact (unchanged _ u G.body past _ below).trans (auxiliary c p base fit m a)

theorem staged (c : Processor s b B) (base : Term k) (v : Fin k → ℕ) (m : ℤ → Bool):
    let l:=base.eval v
    let z:=wordAt (n:=s) m l
    let rp:=wordAt (n:=B) m (l+(s+pinWidth b B))
    let A:=l+stageOffset s b B
    let out:=rows 0 m ((stageRows c base).rows v)
    (∀a:Aux (stage c),out (A+(numbered (stage c) a).val:ℕ)=gateValues (stage c) (Sum.elim z rp) a) ∧
    (∀p:SourcePin b B,out (l+postedOffset c+(pinNo p).val:ℕ)=(stage c).run (Sum.elim z rp) (.inr (.inl p))) ∧
    (∀i:Fin s,out (l+stride c+i.val:ℕ)=(stage c).run (Sum.elim z rp) (.inl i)) ∧
    ∀i:ℕ,i<A → out i=m i:=by
  let l:=base.eval v
  let A:=offset base (stageOffset s b B)
  let p:Fin s ⊕ Fin B → Static.Wire k:=Sum.elim (vector base) (vector (offset base (s+pinWidth b B)))
  let P:=fun i=>(p i).at_ v
  let S:=stage c
  let pick:=takeStep (s:=s) (b:=b) (B:=B)
  let new:=Static.store S (pinWidth b B+s) pick
  have fit (i:Fin s ⊕ Fin B):(P i).cell<A.eval v:=by
    cases i with
    | inl i=>change l+i.val<l+(s+pinWidth b B+B);have:=i.isLt;omega
    | inr i=>change l+(s+pinWidth b B)+i.val<l+(s+pinWidth b B+B);have:=i.isLt;omega
  have observed:(fun i=>sample m (P i))=Sum.elim (wordAt m l) (wordAt m (l+(s+pinWidth b B))):=by
    funext i;cases i with | inl i=>exact vec_read .. | inr i=>exact vec_read ..
  have same:(stageRows c base).rows v=(lower new P (A.eval v)).body:=(Static.exact_ new p A v).1
  rw [same]
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    exact (store_gate S _ pick P (A.eval v) fit m a).trans (congrArg (fun q=>gateValues S q a) observed)
  · intro pin_
    let j:Fin (pinWidth b B+s):=⟨(pinNo pin_).val,by have:=(pinNo pin_).isLt;omega⟩
    have h:=Static.stored_value S _ pick P (A.eval v) fit m j
    rw [observed,show pick j=.inr (.inl pin_) from take_pin pin_] at h
    simpa only [A,offset,Term.plus,Term.eval,Bin.eval,postedOffset,Nat.add_assoc] using h
  · intro i
    let j:Fin (pinWidth b B+s):=⟨pinWidth b B+i.val,by have:=i.isLt;omega⟩
    have h:=Static.stored_value S _ pick P (A.eval v) fit m j
    rw [observed,show pick j=.inl i from take_register i] at h
    simpa only [j,A,offset,Term.plus,Term.eval,Bin.eval,stride,postedOffset,Nat.add_assoc] using h
  · exact fun i hi=>unchanged m (A.eval v) _ (correct new P _ fit).above i hi

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace.staged
