import Paper7.MainUniformSparseQueueFile
import Paper7.MainUniformSparseSchedule

/-! Complete ordinary-machine traversal with a physically printed node
allowance. The stop test uses only the queue. The charge includes both
the live stack and all terminal output records accumulated so far. -/
noncomputable section
namespace Paper7.MainUniform.SparseQueue.Problem
open MainSparse SparseCodes SparseBits NativeDfsControl NativeDfsControl.Files Numbers
variable {k:ℕ}
def input (p:Problem k):Word:=pair (header p.n p.M) (pair (tally p.D) (pair (form k p.root.F.val) (tally p.cap)))
def tape (p:Problem k) (j:ℕ):Word:=(p.state j).file p.M
def output (p:Problem k):Word:=complete (p.state p.rounds).done_
theorem allowance (p:Problem k):
    (header p.n p.M).length≤p.input.length ∧ p.D≤p.input.length ∧ capacity p.n k≤p.input.length ∧ p.cap≤p.input.length:=by
  simp only [input,NativeDfsLeaf.Product.pair_size,form,List.length_ofFn,tally,List.length_replicate];omega
theorem size (p:Problem k) (k2:2≤k) (j:ℕ) (bound:j≤p.rounds): (p.tape j).length≤40*(p.input.length+1)^2:=by
  let r:=p.state j;let Z:=p.input.length;let W:=capacity p.n k
  obtain ⟨head,d,slots,limit⟩:=p.allowance
  obtain ⟨sz,safe⟩:=p.room j
  have max_:j≤Z:=bound.trans ((p.fee k2).trans limit)
  have tq:r.todo.length≤Z+1:=by change (p.state j).todo.length≤_;omega
  have td:r.done_.length≤Z+1:=by change (p.state j).done_.length≤_;omega
  have raw (f:Frame p.n k) (h:f∈r.todo):f.file.length≤2*p.D+W+1:=by
    have below:=safe f h;simp only [Frame.file,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,form,List.length_ofFn];dsimp [W];omega
  have q:(queue r.todo).length≤(Z+1)*(2*(2*Z+Z+1)+1):=by
    have cost:=CnfSource.framed Frame.file r.todo (2*p.D+W+1) raw
    apply cost.trans (Nat.mul_le_mul tq ?_);dsimp only [W,Z];omega
  have done:(masks r.done_).length≤(Z+1)*(2*Z+1):=by
    have cost:=CnfSource.framed (fun f:Bounded p.n k=>form k f.val) r.done_ W (fun f _=>by simp only [form,List.length_ofFn];rfl)
    apply cost.trans (Nat.mul_le_mul td ?_);dsimp only [W,Z];omega
  change (r.file p.M).length≤40*(Z+1)^2
  simp only [Run.file,complete,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
  change (header p.n p.M).length≤Z at head
  nlinarith only [q,done,head,tq,td]
abbrev Index (k:ℕ):=Σp:Problem k,Fin p.rounds
def current (z:Index k):Current k:=
  let p:=z.1;let r:=p.state z.2.val
  let hit:r.todo≠[]:=fun e=>(Nat.not_le_of_lt z.2.isLt) ((p.terminal z.2.val).mp e)
  ⟨p.n,p.M,p.positive,r.todo.head hit,r.todo.tail,r.done_⟩
theorem sourceEq (z:Index k):(current z).r=z.1.state z.2.val:=by
  have hit:(z.1.state z.2.val).todo≠[]:=fun e=>z.2.isLt.not_ge ((z.1.terminal z.2.val).mp e)
  change Run.mk ((z.1.state z.2.val).todo.head hit::(z.1.state z.2.val).todo.tail) _=_
  rw [List.cons_head_tail];rfl
theorem step (kp:0<k):Computes (fun z:Index k=>z.1.tape z.2.val) (fun z=>decide (z.2.val+1=z.1.rounds)::z.1.tape (z.2.val+1)):=by
  let src:=fun z:Index k=>z.1.tape z.2.val
  have input_:Computes src (Current.input∘current):=(copy src).computes.congr (fun z=>(congrArg (Run.file z.1.M) (sourceEq z)).symm)
  apply (input_.then_ ((Current.step kp).reindex current)).congr;intro z
  have same:(current z).r.next (current z).M (current z).mp=z.1.state (z.2.val+1):=by
    change ((current z).r.next z.1.M z.1.positive)=(z.1.state z.2.val).next z.1.M z.1.positive;rw [sourceEq]
  change ((current z).r.next _ _).todo.isEmpty::(((current z).r.next _ _).file z.1.M)=_
  rw [same];apply congrArg₂ List.cons _ rfl
  apply Bool.eq_iff_iff.mpr;rw [List.isEmpty_iff,decide_eq_true_eq,z.1.terminal];have h:=z.2.isLt;omega
theorem computed (k2:2≤k):Computes (input (k:=k)) output:=by
  have init_:Prints input (fun p:Problem k=>p.tape 0):=by
    let t:=copy (input (k:=k))
    have frame:=t.second.first.both t.second.second.first
    have stack:=frame.both (constant input [])
    have res:=t.first.both ((constant input (tally 1)).both (stack.both (constant input (pair [] []))))
    apply res.congr;intro p;change _=(Run.mk [p.root] []).file p.M;rw [Run.file,queue_cons];rfl
  have finish:Prints (fun p:Problem k=>p.tape p.rounds) output:=(copy _).second.second.second
  apply Loops.bounded input output rounds tape live 40 2 (fun p=>p.size k2) 1 1 _ init_ finish (step (Nat.zero_lt_two.trans_le k2))
  intro p;have h:=(p.fee k2).trans p.allowance.2.2.2;simp only [pow_one,one_mul];omega
end Paper7.MainUniform.SparseQueue.Problem
#print axioms Paper7.MainUniform.SparseQueue.Problem.computed
