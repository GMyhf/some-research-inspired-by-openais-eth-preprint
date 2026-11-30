import Paper7.QuadraticVerifierPhysicalReplaySpace
import Paper7.WordMultiTapePlacedState

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open WordSimulation.MultiTape

theorem composed (L : Machine q k B) (R : Machine r k B) (b c : Fin r→Bool) (C : Config q k B)
    (t u bound : ℕ) (home:∀i,C.head i=0) (halted:L.table[code (read (run L C t))]=none)
    (rightSpace:Contained R (Sequential.transfer b (run L C t)) u bound):
    ∃v,v≤t+1+u ∧ Contained (Sequential.machine L R b) (Sequential.leftState c C) v (t+1+bound) ∧
    run (Sequential.machine L R b) (Sequential.leftState c C) v=
      Sequential.rightState (run L C t).register (run R (Sequential.transfer b (run L C t)) u):=by
  obtain ⟨s,small,live,stop,eq⟩:=Sequential.earliest L C t halted
  refine ⟨s+1+u,by omega,?_,?_⟩
  · intro z hz i;by_cases early:z≤s+1
    · have move:=reach (Sequential.machine L R b) (Sequential.leftState c C) z i
      change C.head i-(z:ℤ)≤_ ∧ _≤C.head i+z at move
      rw [home] at move;exact ⟨by omega,by omega⟩
    · let p:=z-(s+1);have tick:z=s+1+p:=by dsimp [p];omega
      have before:p≤u:=by omega
      rw [tick,Sequential.execute L R b c C s p live stop,eq]
      have span:=rightSpace p before i
      change -((t+1+bound:ℕ):ℤ)≤(run R _ p).head i ∧ (run R _ p).head i≤((t+1+bound:ℕ):ℤ)
      exact ⟨by omega,by omega⟩
  · rw [Sequential.execute L R b c C s u live stop,eq]

theorem placed_space (tapes : Placement.Layout k K) (tracks : Placement.Layout B A) (M : Machine q k B) (C : Config q K A)
    (u big little : ℕ) (old:∀i,-(big:ℤ)≤C.head i ∧ C.head i≤(big:ℤ))
    (restricted:Contained M (Placement.restrict tapes tracks C) u little):
    Contained (Placement.machine tapes tracks M) C u (big+little):=by
  intro t h i;cases dec:tapes.lookup i with
  | none=>
    have same (z : ℕ):(run (Placement.machine tapes tracks M) C z).head i=C.head i:=by
      induction z with
      | zero=>rfl
      | succ z ih=>rw [run,(Placement.unused_tape tapes tracks M _ i dec).1,ih]
    rw [same];have hh:=old i;exact ⟨by omega,by omega⟩
  | some j=>
    have slot:=tapes.slot_lookup i j dec
    have exact_:=congrArg (fun D=>D.head j) (Placement.run_exact tapes tracks M C t)
    change (run (Placement.machine tapes tracks M) C t).head (tapes.slot j)=(run M (Placement.restrict tapes tracks C) t).head j at exact_
    rw [slot] at exact_;rw [exact_];have hh:=restricted t h j;exact ⟨by omega,by omega⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay.composed
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay.placed_space

