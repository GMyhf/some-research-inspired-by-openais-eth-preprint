import Paper7.NativeDfsCallbackSpace

namespace Paper7.WordSimulation.MultiTape.Subroutine
open Sequential QuadraticVerifier.RankReduction.Physical.Walsh.Replay

theorem left_until (I:Interface q r) (L:Machine q k B) (R:Machine r k B)
    (b:Fin r→Bool) (C:Config q k B) (t:ℕ) (live:∀j<t,L.table[code (read (run L C j))]≠none):
    run (machine I L R) (leftState b C) t=leftState b (run L C t):=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [run,ih (fun j hj=>live j (by omega)),step_left I L R b _ (live t (by omega)),run]

theorem approach (I:Interface q r) (L:Machine q k B) (R:Machine r k B)
    (b:Fin r→Bool) (C:Config q k B) (t W:ℕ)
    (stop:L.table[code (read (run L C t))]=none) (space:Contained L C t W):
    ∃u≤t,Contained (machine I L R) (leftState b C) u W ∧
      run (machine I L R) (leftState b C) u=leftState b (run L C t):=by
  obtain ⟨s,hs,live,_,last⟩:=earliest L C t stop
  refine ⟨s,hs,?_,(left_until I L R b C s live).trans (congrArg (leftState b) last)⟩
  intro j hj i
  rw [left_until I L R b C j (fun h hh=>live h (hh.trans_le hj))]
  exact space j (hj.trans hs) i

theorem joined_space (M:Machine q k B) (X Y:Config q k B) (t u p w:ℕ) (next:run M X t=Y)
    (first:Contained M X t p) (second:Contained M Y u w):
    Contained M X (t+u) (max p w):=by
  intro j hj i;by_cases early:j≤t
  · have bounds:=first j early i;exact ⟨by omega,by omega⟩
  · have steps:j=t+(j-t):=by omega
    rw [steps,Sequential.run_add,next];have bounds:=second (j-t) (by omega) i
    exact ⟨by omega,by omega⟩

end Paper7.WordSimulation.MultiTape.Subroutine
#print axioms Paper7.WordSimulation.MultiTape.Subroutine.approach
