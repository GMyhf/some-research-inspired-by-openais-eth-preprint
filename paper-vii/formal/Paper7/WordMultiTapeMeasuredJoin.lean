import Paper7.WordMultiTapeComposition

namespace Paper7.WordSimulation.MultiTape.Sequential

theorem joined (L : Machine q k B) (R : Machine r k B) (b c : Fin r→Bool) (C : Config q k B)
    (t u : ℕ) (V W : Config r k B) (leftStop : L.table.get (code (read (run L C t)))=none)
    (handoff : transfer b (run L C t)=V) (rightRun : run R V u=W) (end_ : R.table.get (code (read W))=none) :
    ∃j,j≤t+1+u ∧ (machine L R b).table.get (code (read (run (machine L R b) (leftState c C) j)))=none ∧
      run (machine L R b) (leftState c C) j=rightState (run L C t).register W:=by
  have stop : R.table[code (read (run R (transfer b (run L C t)) u))]=none:=by rw [handoff,rightRun];exact end_
  obtain ⟨j,hj,clean,whole⟩:=stopped_composition L R b c C t u leftStop stop
  rw [handoff,rightRun] at whole;exact ⟨j,hj,clean,whole⟩

end Paper7.WordSimulation.MultiTape.Sequential
#print axioms Paper7.WordSimulation.MultiTape.Sequential.joined
