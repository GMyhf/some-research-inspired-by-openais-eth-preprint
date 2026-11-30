import Paper7.NormalBarrierSparseWalshCITapeLoopFrame
import Paper7.NormalBarrierSparseWalshCITapeSortFile

/-! Genuine repeated ordinary execution with linear packaging even when
the first and last reconstruction states have exponentially many cells. -/
namespace Paper7.NormalBarrier.SparseWalshCI.LoopFrame
open WordSimulation.MultiTape NativeDfsControl NativeDfsControl.Files NativeDfsControl.Exchange
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem run (D:Decider) (o:Fin D.k):∃Z:Decider,∃port:Fin Z.k,∃C:ℕ,∀(n:ℕ) (states:ℕ→Word) (L T:ℕ),
    0<n→(∀j≤n,(states j).length≤L)→
    (∀j<n,∃u≤T,FileCall.Returns D o (Fields.word (false::states j))
      (Fields.word (decide (j+1=n)::states (j+1))) u u)→
    ∃u≤((n+1)*C)*(L+T+1),FileCall.Returns Z port (Fields.word (states 0)) (Fields.word (states n)) u u := by
  classical
  obtain ⟨W,i,A,wrap_⟩:=wrapRun
  obtain ⟨V,j,B,trim_⟩:=trimRun
  let core:=Controller.device D o;let cx:=Controller.output D o
  let first:=call W i core;let mid:=Preparation.slot i cx
  refine ⟨call first mid V,Preparation.slot mid j,A+4*B+148,?_⟩
  intro n x L T pos sizes step
  let clock:=fun a:ℕ=>if lt_:a<n then (step a lt_).choose else 0
  let bit:=fun a:ℕ=>decide (a=n)
  have info (a:ℕ) (h:a<n):clock a≤T ∧ FileCall.Returns D o (Fields.word (false::x a))
      (Fields.word (bit (a+1)::x (a+1))) (clock a) (clock a):=by
    dsimp only [clock];rw [dif_pos h];exact (step a h).choose_spec
  have trace:Controller.Runs D o n x clock clock bit:=by
    refine ⟨by simp [bit,Nat.ne_of_lt pos],by simp [bit],?_⟩;intro a h;exact ⟨by simp [bit,Nat.ne_of_lt h],(info a h).2⟩
  obtain ⟨u,cu,su⟩:=wrap_ (x 0)
  obtain ⟨v,cv,sv⟩:=Controller.framed D o n x clock clock bit trace
  obtain ⟨w,cw,sw⟩:=trim_ (x n)
  obtain ⟨a,ca,sa⟩:=FileCall.executed W i core cx _ _ _ _ _ _ _ su sv
  obtain ⟨b,cb,sb⟩:=FileCall.executed first mid V j _ _ _ _ _ _ _ sa sw
  let F:=L+T+1
  have old:=sizes 0 (Nat.zero_le _);have last:=sizes n le_rfl
  have p:u≤A*F:=by rw [Nat.mul_comm];exact cu.trans (Nat.mul_le_mul_right _ (by dsimp [F];omega))
  have q:w≤(4*B)*F:=by
    rw [Encoding.length_] at cw
    have h:2*(x n).length+3+1≤F*4:=by dsimp [F];omega
    exact cw.trans ((Nat.mul_le_mul_right B h).trans_eq (by ring))
  have c:=Controller.spent_le x clock n L T sizes (fun a h=>(info a h).1)
  have local_:116*(L+1)+28*T≤144*F:=by dsimp [F];omega
  have loop:=c.trans (Nat.mul_le_mul_left n local_)
  have travel:v≤2+(n*144)*F:=by rw [Nat.mul_assoc];omega
  have posF:0<F:=by dsimp [F];omega
  refine ⟨b,?_,TapeSort.clock sb⟩
  calc
    b≤(A+4*B+4+n*144)*F:=by rw [Nat.add_mul,Nat.add_mul,Nat.add_mul];omega
    _≤((n+1)*(A+4*B+148))*F:=Nat.mul_le_mul_right F (by nlinarith [Nat.zero_le (n*A),Nat.zero_le (n*B)])
end Paper7.NormalBarrier.SparseWalshCI.LoopFrame
#print axioms Paper7.NormalBarrier.SparseWalshCI.LoopFrame.run

