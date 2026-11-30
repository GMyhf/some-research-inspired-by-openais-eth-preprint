import Paper7.WordMemoryForwardClock

/-! One forward shared circuit computes all actual read replies and
the final state, starting with any previous write history. -/
namespace Paper7.WordSimulation.PackedLog.Reply
open Arithmetic

def forward (c : Processor s b B) (h : ℕ) : (n : ℕ)→Block (Context s b B h) (Observed s B n)
  | 0=>.wire (Sum.elim Sum.inl (fun z=>Fin.elim0 z.1))
  | n+1=>clock c (forward c (h+1) n)

def result (c : Processor s b B) (v : State s) (mem : Memory b B) (n : ℕ) : Observed s B n→Bool:=
  let E:=execute c v mem n
  Sum.elim E.finalState (fun z=>bits (E.replies[z.1.val]'(by rw [show E.replies.length=n from replies_length ..];exact z.1.isLt)) z.2)

theorem result_cons (c : Processor s b B) (v : State s) (mem : Memory b B) (n : ℕ) :
    let p:=portAction c v
    let a:=response mem p
    addReply a (result c (next c v a) (afterWrite mem p) n)=result c v mem (n+1):=by
  funext z
  cases z with
  | inl i=>rfl
  | inr z=>rcases z with ⟨i,j⟩;refine Fin.cases rfl (fun u=>?_) i;rfl

theorem forward_value (c : Processor s b B) (h n : ℕ) (v : State s) (r : Fin h→Pins b B) :
    (forward c h n).run (bank v r)=result c v (history h r) n:=by
  induction n generalizing h v with
  | zero=>funext z;cases z with | inl i=>rfl | inr z=>exact Fin.elim0 z.1
  | succ n ih=>
    rw [forward,clock_value,ih,history_push]
    exact result_cons c v (history h r) n

def coefficient (c : Processor s b B) (n : ℕ):=c.issue.gates+c.advance.gates+(2+B+n*(2*b+3+3*B))

theorem forward_cost (c : Processor s b B) (h n : ℕ) : (forward c h n).gates≤n*coefficient c (h+n):=by
  induction n generalizing h with
  | zero=>simp [forward,Block.gates]
  | succ n ih=>
    rw [forward,clock_cost,Nat.succ_mul n]
    have e : (h+1)+n=h+(n+1):=by omega
    have tail:=ih (h+1)
    rw [e] at tail
    have mon : h*(2*b+3+3*B)≤(h+(n+1))*(2*b+3+3*B):=Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    change _≤n*coefficient c (h+(n+1))+(c.issue.gates+c.advance.gates+(2+B+(h+(n+1))*(2*b+3+3*B)))
    omega

def unused : Context s b B 0→Fin s:=Sum.elim id (fun z=>Fin.elim0 z.1)
def compute (c : Processor s b B) (n : ℕ):=(forward c 0 n).reindex unused

theorem compute_value (c : Processor s b B) (n : ℕ) (v : State s) : (compute c n).run v=result c v (fun _=>0) n:=by
  let empty : Fin 0→Pins b B:=Fin.elim0
  have e : v ∘ unused=bank v empty:=by funext z;cases z with | inl i=>rfl | inr z=>exact Fin.elim0 z.1
  rw [compute,Block.run_reindex,e,forward_value];rfl

theorem compute_cost (c : Processor s b B) (n : ℕ) : (compute c n).gates≤n*coefficient c n:=by
  simpa only [compute,Block.gates_reindex,Nat.zero_add] using forward_cost c 0 n

end Paper7.WordSimulation.PackedLog.Reply
#print axioms Paper7.WordSimulation.PackedLog.Reply.compute_value
#print axioms Paper7.WordSimulation.PackedLog.Reply.compute_cost
