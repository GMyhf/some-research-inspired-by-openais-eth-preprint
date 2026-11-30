import Paper7.WordMemoryReplyScan

/-! A forward clock physically represented by bounded-fan-in gates.
It issues the actual request, selects its reply from the earlier writes
and advances the actual processor. The newest request enters the front
of the history, retaining shared wires for all earlier request fields. -/
namespace Paper7.WordSimulation.PackedLog.Reply
open Arithmetic

abbrev Context (s b B h : ℕ):=Fin s ⊕ (Fin h×SourcePin b B)
abbrev Observed (s B n : ℕ):=Fin s ⊕ (Fin n×Fin B)
abbrev Issued (s b B h : ℕ):=Context s b B h ⊕ SourcePin b B
abbrev Answered (s b B h : ℕ):=Issued s b B h ⊕ Fin B
abbrev Advanced (s b B h : ℕ):=Answered s b B h ⊕ Fin s

def bank (v : State s) (r : Fin h→Pins b B) : Context s b B h→Bool:=Sum.elim v (fun z=>r z.1 z.2)
def old (i : Fin h) (p : SourcePin b B) : Issued s b B h:=.inl (.inr (i,p))
def args : Fin s⊕Fin B→Answered s b B h:=Sum.elim (fun i=>.inl (.inl (.inl i))) Sum.inr
def continued : Context s b B (h+1)→Advanced s b B h:=Sum.elim Sum.inr (fun z=>
  Fin.cases (.inl (.inl (.inr z.2))) (fun i=>.inl (.inl (.inl (.inr (i,z.2))))) z.1)
def joined : Observed s B (n+1)→Advanced s b B h⊕Observed s B n:=Sum.elim (fun i=>.inr (.inl i)) (fun z=>
  Fin.cases (.inl (.inl (.inr z.2))) (fun i=>.inr (.inr (i,z.2))) z.1)
def push (p : Pins b B) (r : Fin h→Pins b B) : Fin (h+1)→Pins b B:=Fin.cases p r
def addReply (r : BitVec B) (v : Observed s B n→Bool) : Observed s B (n+1)→Bool:=
  Sum.elim (fun i=>v (.inl i)) (fun z=>Fin.cases (bits r z.2) (fun j=>v (.inr (j,z.2))) z.1)

def clock (c : Processor s b B) (tail : Block (Context s b B (h+1)) (Observed s B n)) :
    Block (Context s b B h) (Observed s B (n+1)):=
  (c.issue.reindex Sum.inl).thread ((reply Sum.inr h old).thread ((c.advance.reindex args).thread
    ((tail.reindex continued).thread (.wire joined))))

theorem clock_cost (c : Processor s b B) (tail : Block (Context s b B (h+1)) (Observed s B n)) :
    (clock c tail).gates=c.issue.gates+c.advance.gates+(2+B+h*(2*b+3+3*B))+tail.gates:=by
  simp only [clock,Block.gates_thread,Block.gates_reindex,Block.gates,reply_cost];omega

theorem history_push (p : Pins b B) (r : Fin h→Pins b B) :
    history (h+1) (push p r)=afterWrite (history h r) (rawAction p):=by simp [history,push]

theorem clock_value (c : Processor s b B) (tail : Block (Context s b B (h+1)) (Observed s B n)) (v : State s) (r : Fin h→Pins b B) :
    let a:=response (history h r) (portAction c v)
    (clock c tail).run (bank v r)=addReply a (tail.run (bank (next c v a) (push (c.issue.run v) r))) :=by
  let p:=c.issue.run v
  let a:=response (history h r) (rawAction p)
  let I:=Sum.elim (bank v r) p
  let A:=Sum.elim I (bits a)
  let D:=Sum.elim A (next c v a)
  have answered : (reply Sum.inr h (old (s:=s))).run I=bits a:=reply_value Sum.inr I h old
  have step_ : A ∘ args=stageInput v a:=by funext z;cases z <;> rfl
  have next_ : D ∘ continued=bank (next c v a) (push p r):=by
    funext z;cases z with
    | inl i=>rfl
    | inr z=>rcases z with ⟨i,j⟩;refine Fin.cases rfl (fun u=>?_) i;rfl
  have execution : (clock c tail).run (bank v r)=(Block.wire joined).run (Sum.elim D (tail.run (D ∘ continued))):=by
    have hv : bank v r ∘ Sum.inl=v:=rfl
    simp only [clock,Block.run_thread,Block.run_reindex,hv,
      show Sum.elim (bank v r) (c.issue.run v)=I from rfl,answered,
      show Sum.elim I (bits a)=A from rfl,step_,
      show c.advance.run (stageInput v a)=next c v a from rfl,
      show Sum.elim A (next c v a)=D from rfl]
  rw [execution,next_]
  funext z;cases z with
  | inl i=>rfl
  | inr z=>rcases z with ⟨i,j⟩;refine Fin.cases rfl (fun u=>?_) i;rfl

end Paper7.WordSimulation.PackedLog.Reply
#print axioms Paper7.WordSimulation.PackedLog.Reply.clock_value
#print axioms Paper7.WordSimulation.PackedLog.Reply.clock_cost
