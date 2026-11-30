import Paper7.WordMultiTapeSubroutine
import Paper7.QuadraticVerifierPhysicalReplayComposition

/-! Pause at a real finite-table call, run the callee to its first
halt, and return to caller control on the same tape configuration.
The head-space accounting uses the whole physical path of the
callee, including the entry and return instructions. -/
namespace Paper7.WordSimulation.MultiTape.Subroutine
open Sequential QuadraticVerifier.RankReduction.Physical.Walsh.Replay

theorem bounded (I:Interface q r) (L:Machine q k B) (R:Machine r k B)
    (b:Fin r→Bool) (C:Config q k B) (t W:ℕ)
    (stop:L.table[code (read C)]=none) (calling:I.calling C.register=true)
    (callee:R.table[code (read (run R (enter I C) t))]=none)
    (space:Contained R (enter I C) t W):
    ∃u≤t+2,Contained (machine I L R) (leftState b C) u W ∧
      run (machine I L R) (leftState b C) u=
        leftState (run R (enter I C) t).register (leave I C.register (run R (enter I C) t)):=by
  let A:=enter I C;let M:=machine I L R;let S:=leftState b C
  obtain ⟨s,small,live,halt,eq⟩:=earliest R A t callee
  have first:run M S 1=rightState C.register A:=step_enter I L R b C stop calling
  have inside (j:ℕ) (hj:j≤s):run M S (1+j)=rightState C.register (run R A j):=by
    rw [Sequential.run_add,first];exact run_right I L R _ _ j (fun h hh=>live h (hh.trans_le hj))
  have returned:run M S (1+s+1)=leftState (run R A s).register (leave I C.register (run R A s)):=by
    rw [run,inside s le_rfl];exact step_leave I L R _ _ halt
  refine ⟨1+s+1,by omega,?_,returned.trans (by rw [eq])⟩
  intro j hj i
  by_cases zero:j=0
  · subst j;exact space 0 (Nat.zero_le _) i
  by_cases last:j=1+s+1
  · subst j;rw [returned];exact space s small i
  have j':j=1+(j-1):=by omega
  rw [j',inside (j-1) (by omega)]
  exact space (j-1) (by omega) i

/-- The body of a subroutine may be placed in a proper set of tapes.
An untouched caller tape contributes its original absolute position. -/
theorem placed_bound (tapes:Placement.Layout k K) (tracks:Placement.Layout B A) (R:Machine r k B)
    (back:Config r K A) (C:Config r k B) (t P W:ℕ)
    (old:∀i,tapes.lookup i=none→-(P:ℤ)≤back.head i ∧ back.head i≤(P:ℤ))
    (space:Contained R C t W):
    Contained (Placement.machine tapes tracks R) (Placement.fill tapes tracks back C) t (max P W):=by
  intro j hj i;rw [Placement.run_fill]
  cases h:tapes.lookup i with
  | none=>
    have e:=old i h
    change -((max P W:ℕ):ℤ)≤(tapes.lookup i).elim (back.head i) (run R C j).head ∧
      (tapes.lookup i).elim (back.head i) (run R C j).head≤((max P W:ℕ):ℤ)
    rw [h,Option.elim_none];exact ⟨by omega,by omega⟩
  | some z=>
    have e:=space j hj z
    change -((max P W:ℕ):ℤ)≤(tapes.lookup i).elim (back.head i) (run R C j).head ∧
      (tapes.lookup i).elim (back.head i) (run R C j).head≤((max P W:ℕ):ℤ)
    rw [h,Option.elim_some];exact ⟨by omega,by omega⟩

end Paper7.WordSimulation.MultiTape.Subroutine
#print axioms Paper7.WordSimulation.MultiTape.Subroutine.bounded
#print axioms Paper7.WordSimulation.MultiTape.Subroutine.placed_bound
