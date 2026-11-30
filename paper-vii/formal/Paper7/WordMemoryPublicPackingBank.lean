import Paper7.WordMemoryPublicPackingSource

/-! The full physical padded word bank equals the input to the original
bitonic verifier, row by row and bit by bit, while the original processor
prefix remains intact. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
open Arithmetic MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open Bitonic
open ProcessorTrace (pinWidth requestAt)

def recordsBefore (c : Processor s b B) (n S k base dummy : Term p) (v : Fin p → ℕ) (h : ℕ):=
  (List.range h).flatMap (fun j=>(body c n.up S.up k.up base.up dummy.up index).chunks (extend v j))

theorem bank_prefix (c : Processor s b B) (n S k base dummy : Term p) (v : Fin p → ℕ) (m : ℤ → Bool)
    (dy:S.eval v=slots (k.eval v)) (f : Fin (n.eval v) × SourcePin b B → Bool)
    (room:∀j<S.eval v,portNo c (n.eval v) (dummy.eval v) j+pinWidth b B ≤ base.eval v)
    (ports:∀j<S.eval v,requestAt m (portNo c (n.eval v) (dummy.eval v) j)=sourcePins f j)
    (h : ℕ) (fit:h ≤ S.eval v):
    let W:=PackedLog.width b B (k.eval v)
    let A:=result (recordsBefore c n S k base dummy v h) m
    A.2=[] ∧
    (∀i<h,∀j:Fin W,A.1 (slot (base.eval v) W i+j.val:ℕ)=lane (k.eval v) i (sourcePins f i) j.val) ∧
    ∀u:ℕ,u<base.eval v → A.1 u=m u:=by
  let W:=PackedLog.width b B (k.eval v)
  let D:=base.eval v
  induction h with
  | zero=>exact ⟨rfl,fun _ bad=>by omega,fun _ _=>rfl⟩
  | succ h ih=>
    let P:=result (recordsBefore c n S k base dummy v h) m
    obtain ⟨empty,before_,old⟩:=ih (by omega)
    let w:=extend v h
    have hfit:h<S.eval v:=by omega
    have step:=body_value c n.up S.up k.up base.up dummy.up (index (k:=p)) w P.1
      (by exact (Term.lifted ..).trans (dy.trans (congrArg slots (Term.lifted ..)).symm))
      (by simpa only [w,Term.lifted,index_value] using room h hfit)
    simp only [w,Term.lifted,index_value] at step
    let at_:=portNo c (n.eval v) (dummy.eval v) h
    have source:requestAt (b:=b) (B:=B) P.1 at_=sourcePins f h:=by
      rw [←ports h hfit];funext pin_
      exact old _ (by have bound:at_+pinWidth b B ≤ D:=room h hfit;have:=(ProcessorTrace.pinNo pin_).isLt;omega)
    rw [source] at step
    have combine_:recordsBefore c n S k base dummy v (h+1)=
        recordsBefore c n S k base dummy v h++(body c n.up S.up k.up base.up dummy.up index).chunks w:=by
      rw [recordsBefore,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil];rfl
    rw [combine_,joined]
    refine ⟨?_,?_,?_⟩
    · change P.2++_= [];rw [show P.2=[] from empty,List.nil_append];exact step.1
    · intro i hi j
      by_cases atEnd:i=h
      · subst i
        let jj:Fin (PackedLog.width b B (k.up.eval (extend v h))):=⟨j.val,by simpa only [Term.lifted] using j.isLt⟩
        have hit:=step.2.1 jj
        simpa only [jj,Term.lifted] using hit
      · have dis:=ordered_slots D W i h (by omega)
        exact (step.2.2 _ (Or.inl (by change slot D W i+j.val<slot D W h;have:=j.isLt;omega))).trans (before_ i (by omega) j)
    · intro a ha
      exact (step.2.2 a (Or.inl (by change a<slot D W h;unfold slot;change a<D at ha;omega))).trans (old a ha)

theorem full_bank (c : Processor s b B) (n S k base dummy : Term p) (v : Fin p → ℕ) (m : ℤ → Bool)
    (dy:S.eval v=slots (k.eval v)) (f : Fin (n.eval v) × SourcePin b B → Bool)
    (room:∀j<S.eval v,portNo c (n.eval v) (dummy.eval v) j+pinWidth b B ≤ base.eval v)
    (ports:∀j<S.eval v,requestAt m (portNo c (n.eval v) (dummy.eval v) j)=sourcePins f j):
    let A:=result ((packLoop c n S k base dummy).chunks v) m
    A.2=[] ∧ Events.Stored (PackedLog.width b B (k.eval v)) (base.eval v) (S.eval v) A.1 (sourceRows (k.eval v) (actions f)) ∧
      ∀u:ℕ,u<base.eval v → A.1 u=m u:=by
  obtain ⟨empty,bank,kept⟩:=bank_prefix c n S k base dummy v m dy f room ports (S.eval v) le_rfl
  refine ⟨empty,?_,kept⟩
  intro i hi j
  let r:Fin (slots (k.eval v)):=⟨i,dy ▸ hi⟩
  exact (bank i hi j).trans (row_fields f r j).symm

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing.full_bank
