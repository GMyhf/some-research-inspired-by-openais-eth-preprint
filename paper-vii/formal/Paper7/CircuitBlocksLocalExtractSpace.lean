import Paper7.QuadraticVerifierPhysicalReplayComposition

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open WordSimulation.MultiTape

/-- Joining a long space-bounded first computation to a short second computation keeps the larger
of their two proven head bounds, including the switching instant and the first genuine halt. -/
theorem sequential_space (L:Machine q k B) (R:Machine r k B) (b c:Fin r→Bool) (C:Config q k B) (t u W Z:ℕ)
    (left_:Contained L C t W) (halt:L.table[code (read (run L C t))]=none)
    (right_:Contained R (Sequential.transfer b (run L C t)) u Z):
    ∃v,v≤t+1+u ∧ Contained (Sequential.machine L R b) (Sequential.leftState c C) v (max W Z) ∧
    run (Sequential.machine L R b) (Sequential.leftState c C) v=
      Sequential.rightState (run L C t).register (run R (Sequential.transfer b (run L C t)) u):=by
  obtain ⟨s,small,live,stop,eq⟩:=Sequential.earliest L C t halt
  refine ⟨s+1+u,by omega,?_,?_⟩
  · intro z hz i;by_cases early:z≤s
    · rw [Sequential.run_left L R b c C z (fun j hj=>live j (by omega))]
      have span:=left_ z (by omega) i
      change -((max W Z:ℕ):ℤ)≤(run L C z).head i ∧ (run L C z).head i≤((max W Z:ℕ):ℤ)
      exact ⟨by omega,by omega⟩
    · let p:=z-(s+1);have z_:z=s+1+p:=by dsimp [p];omega
      rw [z_,Sequential.execute L R b c C s p live stop,eq]
      have span:=right_ p (by omega) i
      change -((max W Z:ℕ):ℤ)≤(run R _ p).head i ∧ (run R _ p).head i≤((max W Z:ℕ):ℤ)
      exact ⟨by omega,by omega⟩
  · rw [Sequential.execute L R b c C s u live stop,eq]

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay.sequential_space

