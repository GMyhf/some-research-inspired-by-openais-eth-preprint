import Paper7.WordMultiTapeSequential

namespace Paper7.WordSimulation.MultiTape.Sequential
variable {q r k B : ℕ}

theorem run_add (M : Machine q k B) (C : Config q k B) (t u : ℕ) :
    run M C (t+u)=run M (run M C t) u := by
  induction u with
  | zero=>rfl
  | succ u ih=>simpa only [Nat.add_succ,run] using congrArg (step M) ih

theorem halted_run (M : Machine q k B) (C : Config q k B)
    (stop : M.table[code (read C)]=none) (u : ℕ) : run M C u=C := by
  induction u with
  | zero=>rfl
  | succ u ih=>rw [run,ih,halted M C stop]

theorem earliest (M : Machine q k B) (C : Config q k B) (t : ℕ)
    (stop : M.table[code (read (run M C t))]=none) :
    ∃s,s≤t ∧ (∀j<s,M.table[code (read (run M C j))]≠none) ∧
      M.table[code (read (run M C s))]=none ∧ run M C s=run M C t := by
  classical
  let existsStop:∃s,M.table[code (read (run M C s))]=none:=⟨t,stop⟩
  let s:=Nat.find existsStop
  have small:s≤t:=Nat.find_min' existsStop stop
  have halted:M.table[code (read (run M C s))]=none:=Nat.find_spec existsStop
  refine ⟨s,small,fun j hj=>Nat.find_min existsStop hj,halted,?_⟩
  symm
  rw [←Nat.add_sub_of_le small,run_add,halted_run M _ halted]

theorem execute_by (L : Machine q k B) (R : Machine r k B) (b c : Fin r→Bool)
    (C : Config q k B) (t u : ℕ) (stop : L.table[code (read (run L C t))]=none) :
    ∃v,v≤t+1+u ∧ run (machine L R b) (leftState c C) v=
      rightState (run L C t).register (run R (transfer b (run L C t)) u) := by
  obtain ⟨s,small,active,halted,eq⟩:=earliest L C t stop
  refine ⟨s+1+u,by omega,?_⟩
  rw [execute L R b c C s u active halted,eq]

theorem right_stopped (L : Machine q k B) (R : Machine r k B) (b : Fin r→Bool)
    (a : Fin q→Bool) (C : Config r k B) :
    (machine L R b).table[code (read (rightState a C))]=none↔R.table[code (read C)]=none := by
  rw [fetched]
  simp only [command,show read (rightState a C) (.inl (Fin.last (q+r)))=true by simp [read,rightState],
    ↓reduceIte,query_right,Option.map_eq_none_iff]

theorem stopped_composition (L : Machine q k B) (R : Machine r k B) (b c : Fin r→Bool)
    (C : Config q k B) (t u : ℕ)
    (leftStop : L.table[code (read (run L C t))]=none)
    (rightStop : R.table[code (read (run R (transfer b (run L C t)) u))]=none) :
    ∃v,v≤t+1+u ∧
      (machine L R b).table[code (read (run (machine L R b) (leftState c C) v))]=none ∧
      run (machine L R b) (leftState c C) v=
        rightState (run L C t).register (run R (transfer b (run L C t)) u) := by
  obtain ⟨v,small,eq⟩:=execute_by L R b c C t u leftStop
  refine ⟨v,small,?_,eq⟩
  rw [eq,right_stopped]
  exact rightStop

#print axioms execute_by
#print axioms stopped_composition
end Paper7.WordSimulation.MultiTape.Sequential
