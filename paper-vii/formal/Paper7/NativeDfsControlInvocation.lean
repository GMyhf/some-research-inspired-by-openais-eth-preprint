import Paper7.NativeDfsControlBootstrap
import Paper7.NativeDfsControlPulse
import Paper7.NativeDfsControlClock

/-! Suspend and resume a real standard-file callee in a single
fixed work page. Its input is read exactly once from the saved
caller tape. Two returned lanes preserve both bits and occupancy. -/
namespace Paper7.NativeDfsControl.Slice
open WordSimulation.MultiTape UniformTableau CounterCode.Stmt.Emitter Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.Walsh QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open ReductionLanguages

def invocation (D:Decider) (o:Fin D.k) (src a n R d K:Term h):Family h:=
  .seq (prepareCall D src a n R) (pulse D.machine o (frameStart a n) R d K)

def Delivered (S:Config q k 2) (o:Fin k) (m:ℤ→Bool) (d K:ℕ):Prop:=
  ∀i:Fin K,m (d+i.val:ℕ)=S.tape o i.val 0 ∧ m (d+K+i.val:ℕ)=S.tape o i.val 1

theorem invoked (D:Decider) (o:Fin D.k) (src a n R d K:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (C:Config D.q D.k 2) (low:1<d.eval v) (room:d.eval v+2*K.eval v≤a.eval v) (width:K.eval v≤R.eval v+1)
    (initial_:m 1=true→∃x:Fin (n.eval v)→Bool,src.eval v+n.eval v≤a.eval v ∧
      (∀i:Fin (n.eval v),m (src.eval v+i.val:ℕ)=x i) ∧ C=D.initial ⟨n.eval v,x⟩)
    (cont:m 1=false→content ((frameStart a n).eval v) ((window (.constant 0) R).eval v) m (-(R.eval v:ℤ)) C)
    (before_:Visible (-(R.eval v:ℤ)) ((window (.constant 0) R).eval v) C)
    (after_:Visible (-(R.eval v:ℤ)) ((window (.constant 0) R).eval v) (step D.machine C)):
    let f:=rows 0 m ((invocation D o src a n R d K).rows v);let S:=step D.machine C
    f 1=false ∧ content ((frameStart a n).eval v) ((window (.constant 0) R).eval v) f (-(R.eval v:ℤ)) S ∧
    f 0=D.machine.table[code (read S)].isNone ∧ Delivered S o f (d.eval v) (K.eval v) ∧
    ∀j:ℕ,1<j→j<a.eval v→(j<d.eval v ∨ d.eval v+2*K.eval v≤j)→f j=m j:=by
  let A:=(frameStart a n).eval v
  have large:a.eval v≤A:=Nat.le_add_right ..
  have init:=prepared D src a n R v m C (by omega) initial_ cont
  let mid:=rows 0 m ((prepareCall D src a n R).rows v)
  have run_:=pulsed D.machine o (frameStart a n) R d K v mid C (by omega) (room.trans large) width init.2.1 before_ after_
  dsimp only;simp only [invocation,Family.rows,rows_append]
  refine ⟨(run_.2.2.2 (1:ℕ) (by omega) (by omega) (Or.inl low)).trans init.1,run_.1,run_.2.1,run_.2.2.1,?_⟩
  intro j pos early away
  exact (run_.2.2.2 j (by omega) (early.trans_le large) away).trans (init.2.2 j early (by omega))

theorem persisted (D:Decider) (o:Fin D.k) (src a n R d K:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (x:Fin (n.eval v)→Bool) (T:ℕ) (new_:m 1=true) (free:src.eval v+n.eval v≤a.eval v)
    (bits:∀i:Fin (n.eval v),m (src.eval v+i.val:ℕ)=x i) (low:1<d.eval v)
    (room:d.eval v+2*K.eval v≤a.eval v) (width:K.eval v≤R.eval v+1)
    (vis:∀u≤T+1,Visible (-(R.eval v:ℤ)) ((window (.constant 0) R).eval v) (run D.machine (D.initial ⟨n.eval v,x⟩) u)):
    let f:=iterateRows ((invocation D o src a n R d K).rows v) m (T+1)
    let S:=run D.machine (D.initial ⟨n.eval v,x⟩) (T+1)
    f 1=false ∧ content ((frameStart a n).eval v) ((window (.constant 0) R).eval v) f (-(R.eval v:ℤ)) S ∧
    f 0=D.machine.table[code (read S)].isNone ∧ Delivered S o f (d.eval v) (K.eval v) ∧
    ∀j:ℕ,1<j→j<a.eval v→(j<d.eval v ∨ d.eval v+2*K.eval v≤j)→f j=m j:=by
  let S:=D.initial ⟨n.eval v,x⟩
  induction T with
  | zero=>
    exact invoked D o src a n R d K v m S low room width (fun _=>⟨x,free,bits,rfl⟩)
      (fun z=>False.elim (Bool.noConfusion (new_.symm.trans z))) (vis 0 (by omega)) (vis 1 le_rfl)
  | succ t ih=>
    let E:=run D.machine S (t+1)
    let state:=iterateRows ((invocation D o src a n R d K).rows v) m (t+1)
    have past:=ih (fun u hu=>vis u (by omega))
    have now:=invoked D o src a n R d K v state E low room width
      (fun z=>False.elim (Bool.noConfusion (past.1.symm.trans z))) (fun _=>past.2.1)
      (vis (t+1) (by omega)) (vis (t+1+1) le_rfl)
    exact ⟨now.1,now.2.1,now.2.2.1,now.2.2.2.1,fun j pos early sep=>
      (now.2.2.2.2 j pos early sep).trans (past.2.2.2.2 j pos early sep)⟩
end Paper7.NativeDfsControl.Slice
#print axioms Paper7.NativeDfsControl.Slice.persisted
