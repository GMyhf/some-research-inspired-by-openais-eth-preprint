import Paper7.NativeDfsControlReturn
import Paper7.QuadraticVerifierPhysicalReplayFamily

/-! Paged simulation with a real halt test after each source clock.
All rounds reuse the same working tape. A suspended DFS prefix and
the complete final register/head/tape window survive the subcall. -/
namespace Paper7.NativeDfsControl.Slice
open WordSimulation.MultiTape UniformTableau BooleanTree CounterCode.Stmt.Emitter Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.Walsh QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def machineStep (M:Machine q k B) (a W:Term h):Family h:=.seq (round M a W) (detect M a W (.constant 0))

theorem execution (M:Machine q k B) (a W:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (o:ℤ) (C:Config q k B)
    (positive:0<a.eval v) (old:content (a.eval v) (W.eval v) m o C)
    (before_:Visible o (W.eval v) C) (after_:Visible o (W.eval v) (step M C)):
    let out:=rows 0 m ((machineStep M a W).rows v)
    content (a.eval v) (W.eval v) out o (step M C) ∧ out 0=M.table[code (read (step M C))].isNone ∧
      ∀i:ℕ,0 < i → i < a.eval v → out i=m i:=by
  let mid:=rows 0 m ((round M a W).rows v)
  have step_:=moved M a W v o C m old before_
  have check:=detected M a W (.constant 0) v mid o (step M C) step_.2 after_
  dsimp only;simp only [machineStep,Family.rows,rows_append]
  refine ⟨fun c=>?_,check.1,fun i pos lt=>(check.2 i (lt.trans_le (Nat.le_add_right ..)) pos.ne').trans (step_.1 i lt)⟩
  have ub:=col_lt (a.eval v) (W.eval v) c
  have lb:a.eval v≤loc (a.eval v) (W.eval v) c:=Nat.le_add_right ..
  exact (check.2 _ ub (positive.trans_le lb).ne').trans (step_.2 c)

theorem simulated (M:Machine q k B) (a W:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (o:ℤ) (C:Config q k B)
    (positive:0<a.eval v) (old:content (a.eval v) (W.eval v) m o C) (T:ℕ)
    (space:∀i≤T,Visible o (W.eval v) (run M C i)):
    let out:=iterateRows ((machineStep M a W).rows v) m T
    content (a.eval v) (W.eval v) out o (run M C T) ∧ (0<T → out 0=M.table[code (read (run M C T))].isNone) ∧
      ∀i:ℕ,0 < i → i < a.eval v → out i=m i:=by
  induction T with
  | zero=>exact ⟨old,fun x=>False.elim (Nat.not_lt_zero _ x),fun _ _ _=>rfl⟩
  | succ t ih=>
    let s:=iterateRows ((machineStep M a W).rows v) m t
    obtain ⟨seen,_,saved⟩:=ih (fun i hi=>space i (hi.trans (Nat.le_succ _)))
    have step_:=execution M a W v s o (run M C t) positive seen (space _ (Nat.le_succ _)) (space _ le_rfl)
    exact ⟨step_.1,fun _=>step_.2.1,fun i pos fit=>(step_.2.2 i pos fit).trans (saved i pos fit)⟩

theorem returned (M:Machine q k B) (a W:Term h):∃A e:ℕ,∀(v:Fin h→ℕ) (N:ℕ), (∀i,v i≤N)→
    ∀(m:ℤ→Bool) (o:ℤ) (C:Config q k B) (t:ℕ),
    0<a.eval v→m 0=false→content (a.eval v) (W.eval v) m o C→
    (∀i≤t+1,Visible o (W.eval v) (run M C i))→
    (∀j<t,M.table[code (read (run M C (j+1)))]≠none)→M.table[code (read (run M C (t+1)))]=none→
    ∃T≤(t+2)*(A*(N+1)^e),∃mem,Outcome (machineStep M a W) v m T (A*(N+1)^e) mem ∧
      content (a.eval v) (W.eval v) mem o (run M C (t+1)) ∧ ∀i:ℕ,0 < i → i < a.eval v → mem i=m i:=by
  obtain ⟨A,e,actual⟩:=uniform (machineStep M a W)
  refine ⟨A,e,?_⟩;intro v N bounded m o C t pos initial_ old vis advance halt
  let F:=machineStep M a W
  have all_ (i:ℕ) (hi:i≤t+1):=simulated M a W v m o C pos old i (fun j hj=>vis j (hj.trans hi))
  have still (j:ℕ) (hj:j<t):iterateRows (F.rows v) m (j+1) 0=false:=by
    rw [(all_ (j+1) (by omega)).2.1 (Nat.succ_pos j)];cases eq_:M.table[code (read (run M C (j+1)))] with
    | none=>exact False.elim (advance j hj eq_)
    | some _=>rfl
  have final:=all_ (t+1) le_rfl
  have stop_:iterateRows (F.rows v) m (t+1) 0=true:=by rw [final.2.1 (Nat.succ_pos _),halt];rfl
  obtain ⟨T,price,real⟩:=actual v N bounded t m initial_ still stop_
  exact ⟨T,price,_,real,final.1,final.2.2⟩
end Paper7.NativeDfsControl.Slice
#print axioms Paper7.NativeDfsControl.Slice.returned
