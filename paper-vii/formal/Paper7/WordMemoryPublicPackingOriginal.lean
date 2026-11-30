import Paper7.WordMemoryPublicPackingBank
import Paper7.WordMemoryPublicProcessorIssue

/-! The original processor archive determines its packed verifier input
without any preloaded padding. An explicit zero-field row is initialized
above the whole processor archive before the gate source visits the slots. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
open Arithmetic MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open Bitonic
open Bitonic.PublicAIG.Render (offset)
open ProcessorTrace

def bankTerm (c : Processor s b B) (n : Term p):=offset (buffer c n) (pinWidth b B)
def prepare (c : Processor s b B) (n S k : Term p):Source p:=
  let none_:=buffer c n
  combine (only (NativeBinary.zeroTemplate (.constant (pinWidth b B)) none_))
    (packLoop c n S k (bankTerm c n) none_)

theorem buffer_value (c : Processor s b B) (n : Term p) (v : Fin p → ℕ):
    (buffer c n).eval v=start c (n.eval v+1)+s:=by
  change (startTerm c (offset n 1)).eval v+s=_;rw [starts];rfl

theorem original_bank (c : Processor s b B) (n S k : Term p) (v : Fin p → ℕ)
    (dy:S.eval v=slots (k.eval v)) (x : State s) (m : ℤ → Bool)
    (archive:∀j<n.eval v,Present c x j m):
    let src:=fun z:Fin (n.eval v) × SourcePin b B=>postedPins c x z.1.val z.2
    let R:=result ((prepare c n S k).chunks v) m
    R.2=[] ∧ Events.Stored (PackedLog.width b B (k.eval v)) ((bankTerm c n).eval v) (S.eval v) R.1
      (sourceRows (k.eval v) (actions src)) ∧ ∀i:ℕ,i<(buffer c n).eval v → R.1 i=m i:=by
  let N:=n.eval v
  let D:=(buffer c n).eval v
  let A:=(bankTerm c n).eval v
  let M:=rows 0 m (NativeBinary.zeroRows (pinWidth b B) D)
  let f:=fun z:Fin N × SourcePin b B=>postedPins c x z.1.val z.2
  have Aeq:A=D+pinWidth b B:=rfl
  have db:D=start c (N+1)+s:=buffer_value ..
  have cleared_:=cleared (pinWidth b B) D m
  have idle:requestAt (b:=b) (B:=B) M D=fun _=>false:=by
    funext p
    exact (congrFun cleared_ (pinNo p)).trans (Nat.zero_testBit _)
  have old (i : ℕ) (h:i<D):M i=m i:=NativeBinary.map_outside _ _ _ _ _ _ _ (Or.inl h)
  have prev (j : ℕ) (hj:j<N):start c j+postedOffset c+pinWidth b B ≤ D:=by
    have bound:=earlier c (show j<N+1 by omega)
    change start c j+(postedOffset c+pinWidth b B) ≤ start c (N+1) at bound
    rw [db];omega
  have room (j : ℕ) (_:j<S.eval v):portNo c N D j+pinWidth b B ≤ A:=by
    unfold portNo;split
    next h=>exact (prev j h).trans (Aeq ▸ Nat.le_add_right ..)
    next _=>exact Aeq.symm.le
  have pins_ (j : ℕ) (_:j<S.eval v):requestAt M (portNo c N D j)=sourcePins f j:=by
    by_cases h:j<N
    · rw [portNo,if_pos h,sourcePins,dif_pos h]
      funext p
      have lim:=prev j h
      exact (old _ (by have:=(pinNo p).isLt;omega)).trans (congrFun (archive j h).posted p)
    · rw [portNo,if_neg h,sourcePins,dif_neg h];exact idle
  have first_:result ((only (NativeBinary.zeroTemplate (.constant (pinWidth b B)) (buffer c n))).chunks v) m=(M,[]):=by
    simp only [only,make,NativeBinary.zero_template];rfl
  obtain ⟨empty,stored,kept⟩:=full_bank c n S k (bankTerm c n) (buffer c n) v M dy f room pins_
  rw [prepare,combine,joined,first_]
  exact ⟨empty,stored,fun i h=>(kept i (by change i<A;change i<D at h;omega)).trans (old i h)⟩

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing.original_bank
