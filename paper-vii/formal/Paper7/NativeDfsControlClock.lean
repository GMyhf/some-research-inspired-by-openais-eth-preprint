import Paper7.NativeDfsControlRunning
import Paper7.WordMultiTapeComposition

/-! A subroutine whose halt time is bounded need not supply a
minimal stopping time to the caller. The actual halt test selects it. -/
namespace Paper7.NativeDfsControl.Slice
open WordSimulation.MultiTape UniformTableau CounterCode.Stmt.Emitter Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

theorem visit (R:ℕ) (o:Int) (lb:-(R:ℤ)≤o) (ub:o≤(R:ℤ)):∃i:Fin (2*R+1),o=position (-(R:ℤ)) i:=by
  let i:=(o+R).toNat
  have zero:0≤o+(R:ℤ):=by omega
  have val:((i:ℕ):ℤ)=o+R:=Int.toNat_of_nonneg zero
  exact ⟨⟨i,by omega⟩,by change o= -(R:ℤ)+(i:ℤ);omega⟩

theorem first_positive (M:Machine q k B) (C:Config q k B) (t:ℕ) (stop:M.table[code (read (run M C t))]=none):
    ∃j≤t,(∀i<j,M.table[code (read (run M C (i+1)))]≠none) ∧
      M.table[code (read (run M C (j+1)))]=none ∧ run M C (j+1)=run M C t:=by
  obtain ⟨u,ut,live,done_,eq_⟩:=Sequential.earliest M C t stop
  cases u with
  | zero=>
    have still:run M C (0+1)=run M C 0:=halted M C done_
    exact ⟨0,Nat.zero_le _,fun i hi=>False.elim (Nat.not_lt_zero i hi),still ▸ done_,still.trans eq_⟩
  | succ s=>exact ⟨s,by omega,fun i hi=>live (i+1) (by omega),done_,eq_⟩

theorem bounded_return (M:Machine q k B) (a R:Term h):∃A e:ℕ,∀(v:Fin h→ℕ) (N:ℕ),(∀i,v i≤N)→
    ∀(m:ℤ→Bool) (C:Config q k B) (t:ℕ),0<a.eval v→m 0=false→
    content (a.eval v) ((window (.constant 0) R).eval v) m (-(R.eval v:ℤ)) C→
    Contained M C t (R.eval v)→M.table[code (read (run M C t))]=none→
    ∃T≤(t+2)*(A*(N+1)^e),∃mem,Outcome (machineStep M a (window (.constant 0) R)) v m T (A*(N+1)^e) mem ∧
      content (a.eval v) ((window (.constant 0) R).eval v) mem (-(R.eval v:ℤ)) (run M C t) ∧
      ∀i:ℕ,0 < i → i < a.eval v → mem i=m i:=by
  let W:=window (.constant 0) R
  obtain ⟨A,e,go⟩:=returned M a W
  refine ⟨A,e,?_⟩;intro v N vals m C t pos low source space stopped
  obtain ⟨j,jt,live,done_,eq_⟩:=first_positive M C t stopped
  have width:W.eval v=2*R.eval v+1:=by rw [window_value];rfl
  have inside (u:ℕ) (hu:u≤j+1):Visible (-(R.eval v:ℤ)) (W.eval v) (run M C u):=by
    intro k
    have here:-(R.eval v:ℤ)≤(run M C u).head k ∧ (run M C u).head k≤(R.eval v:ℤ):=by
      by_cases ht:u≤t
      · exact space u ht k
      · have end_:u=j+1:=by omega
        rw [end_,eq_];exact space t le_rfl k
    rw [width];exact visit _ _ here.1 here.2
  obtain ⟨T,budget,f,run_,result_,saved⟩:=go v N vals m (-(R.eval v:ℤ)) C j pos low source inside live done_
  exact ⟨T,budget.trans (Nat.mul_le_mul_right _ (by omega)),f,run_,eq_ ▸ result_,saved⟩
end Paper7.NativeDfsControl.Slice
#print axioms Paper7.NativeDfsControl.Slice.bounded_return
