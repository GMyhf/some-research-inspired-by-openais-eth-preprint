import Paper7.OrdinaryMenuOracleBatchSize
import Paper7.OrdinaryMenuOracleWork

/-! The same finite ordinary transducer handles every visit, including
the empty batch. Each remaining list element consumes one physical
oracle submission and one return to the saved continuation. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OraclePost
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open OracleHost NormalBarrier
variable {U:Type} {A:Files.Word→Bool} {T:U→ℕ} {S:U→ℕ→Files.Word} {answer:U→Bool}
variable (B:Bank A T S answer)
structure Engine (B:Bank A T S answer) where
  program:Decider
  port:Fin program.k
  coefficient:ℕ
  degree:ℕ
  file:∀i:Cases B,∃t≤coefficient*((workSource B i).length+1)^degree,
    FileCall.Returns program port (Fields.word (workSource B i)) (Fields.word (workResult B i)) t t
theorem engine:Nonempty (Engine B):=by
  obtain ⟨D,o,c,e,call_⟩:=(one_file B).returns
  exact ⟨⟨D,o,c,e,call_⟩⟩
namespace Engine
variable {B} (E:Engine B)
def budget (k:ℕ):=E.coefficient*(k+1)^E.degree
def price (k:ℕ):=charge k (E.budget k)
theorem allowed {k:ℕ} (i:Cases B) (le:(workSource B i).length≤k):
    ∃t≤E.budget k,FileCall.Returns E.program E.port (Fields.word (workSource B i))
      (Fields.word (workResult B i)) t t:=by
  obtain ⟨t,c,exec⟩:=E.file i
  exact ⟨t,c.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ le) _)),exec⟩
theorem ordinary {k:ℕ} (i:LocalCases B) (a b:Bool) (src:Files.Word)
    (hsrc:localSource B i=true::a::b::src) (l:(localSource B i).length≤k)
    (nonempty:∃d tail_,localResult B i=d::tail_) (r:(localResult B i).length≤k):
    Reaches E.program E.port A (E.price k) (localSource B i) (localResult B i):=by
  obtain ⟨d,tail_,hres⟩:=nonempty
  obtain ⟨t,ht,run_⟩:=E.allowed (.inr i) l
  change FileCall.Returns E.program E.port (Fields.word (localSource B i)) (Fields.word (localResult B i)) t t at run_
  rw [hsrc,hres] at run_ ⊢
  exact work E.program E.port A a b d src tail_ run_ (hsrc ▸ l) (hres ▸ r) ht
theorem query {h q:ℕ} (z:Pending B) (lim:Limits (B:=B) z.v h q):
    Reaches E.program E.port A (E.price (fileCapacity h q)) z.prior.waiting z.returned:=by
  have size:=Pending.waiting_fits h q z lim
  obtain ⟨t,ht,run_⟩:=E.allowed (.inl z) size
  exact queried E.program E.port A z.prior.data z.q run_ size (Pending.address_fits h q z lim) ht
theorem receive {h q:ℕ} (z:Pending B) (lim:Limits (B:=B) z.v h q):
    Reaches E.program E.port A (E.price (fileCapacity h q)) z.returned z.later.dispatch:=
  E.ordinary (.inr z) (A z.q) true z.prior.data rfl (Pending.return_fits h q z lim)
    z.later.nonempty (Partial.fits h q z.later lim)
theorem begin_ {h q:ℕ} (v:Visit T) (lim:Limits (B:=B) v h q):
    Reaches E.program E.port A (E.price (fileCapacity h q)) (initial_ (S:=S) v) (firstBatch B v).dispatch:=by
  apply E.ordinary (.inl v) false false (S v.1 v.2.val) rfl _ (firstBatch B v).nonempty (Partial.fits h q (firstBatch B v) lim)
  have size:=lim.current
  change (true::false::false::S v.1 v.2.val).length≤fileCapacity h q
  simp only [List.length_cons,fileCapacity]
  omega
theorem remaining {h q:ℕ} (v:Visit T) (lim:Limits (B:=B) v h q)
    (used todo:List Files.Word) (orig:B.queries v=used++todo):
    let p:Partial B:=⟨v,used,todo,orig⟩
    Reaches E.program E.port A (2*todo.length*E.price (fileCapacity h q)) p.dispatch (next (S:=S) (answer:=answer) v):=by
  induction todo generalizing used with
  | nil=>
    dsimp only
    intro elapsed prior
    exact ⟨0,by simp,prior,rfl⟩
  | cons a rest ih=>
    let z:Pending B:=⟨v,used,a,rest,orig⟩
    let fee:=E.price (fileCapacity h q)
    have proceed:Reaches E.program E.port A (2*rest.length*fee) z.later.dispatch (next (S:=S) (answer:=answer) v):=
      ih (used++[a]) z.later.original
    have answered:=Reaches.then_ E.program E.port A (E.query z lim) (E.receive z lim)
    have joined:=Reaches.then_ E.program E.port A answered proceed
    change Reaches E.program E.port A (2*(rest.length+1)*fee) z.prior.waiting _
    exact Reaches.mono E.program E.port A joined (by change fee+fee+2*rest.length*fee≤2*(rest.length+1)*fee;rw [show 2*(rest.length+1)*fee=fee+fee+2*rest.length*fee by ring])
theorem round {h q:ℕ} (v:Visit T) (lim:Limits (B:=B) v h q):
    Reaches E.program E.port A ((1+2*q)*E.price (fileCapacity h q)) (initial_ (S:=S) v) (next (S:=S) (answer:=answer) v):=by
  have all_:=Reaches.then_ E.program E.port A (E.begin_ v lim) (E.remaining v lim [] (B.queries v) rfl)
  have le:= (query_count (B.queries v)).trans lim.batch
  apply Reaches.mono E.program E.port A all_
  calc
    _=(1+2*(B.queries v).length)*E.price (fileCapacity h q):=by ring
    _≤_:=Nat.mul_le_mul_right _ (by omega)
end Engine
end Paper7.OrdinaryMenuPublic.OraclePost
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.engine
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.Engine.round
