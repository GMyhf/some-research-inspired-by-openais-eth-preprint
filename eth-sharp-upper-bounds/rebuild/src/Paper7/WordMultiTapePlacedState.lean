import Paper7.WordMultiTapeEmbedding

/-! Exact full-state simulation with a preserved physical background.
This is a proof of the run on an already supplied large configuration;
constructing or clearing the background remains an actual caller task. -/
namespace Paper7.WordSimulation.MultiTape.Placement
variable {q k K B A : ℕ}

def fill (tapes : Layout k K) (tracks : Layout B A) (background : Config q K A)
    (C : Config q k B) : Config q K A :=
  ⟨C.register,fun j=>(tapes.lookup j).elim (background.head j) C.head,
    fun j z h=>match tapes.lookup j,tracks.lookup h with
      | some i,some p=>C.tape i z p
      | _,_=>background.tape j z h⟩

theorem restrict_fill (tapes : Layout k K) (tracks : Layout B A)
    (background : Config q K A) (C : Config q k B) :
    restrict tapes tracks (fill tapes tracks background C)=C := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    simp [fill,tapes.lookup_slot]
  · funext i z h
    simp [fill,tapes.lookup_slot,tracks.lookup_slot]

theorem fill_action (tapes : Layout k K) (tracks : Layout B A)
    (background : Config q K A) (C : Config q k B) (a : Action q k B) :
    applyAction (action tapes tracks (read (fill tapes tracks background C)) a)
      (fill tapes tracks background C)=fill tapes tracks background (applyAction a C) := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext j
    cases h:tapes.lookup j <;> simp [fill,action,applyAction,h,displacement]
  · funext j z h
    cases ht:tapes.lookup j <;> cases hb:tracks.lookup h
    all_goals simp only [fill,applyAction,action,read,ht,hb,Option.elim_none,Option.elim_some,Sum.elim_inr]
    all_goals split_ifs <;> simp_all

theorem step_fill (tapes : Layout k K) (tracks : Layout B A) (M : Machine q k B)
    (background : Config q K A) (C : Config q k B) :
    step (machine tapes tracks M) (fill tapes tracks background C)=
      fill tapes tracks background (step M C) := by
  cases eq:M.table[code (read C)] with
  | none=>
    have stop:(machine tapes tracks M).table[code (read (fill tapes tracks background C))]=none:=by
      simp only [fetched,restrict_fill,eq,Option.map_none]
    rw [halted _ _ stop,halted _ _ eq]
  | some a=>
    unfold step result
    rw [fetched]
    simp only [restrict_fill,eq,Option.map_some,Option.getD_some]
    exact fill_action tapes tracks background C a

theorem run_fill (tapes : Layout k K) (tracks : Layout B A) (M : Machine q k B)
    (background : Config q K A) (C : Config q k B) (t : ℕ) :
    run (machine tapes tracks M) (fill tapes tracks background C) t=
      fill tapes tracks background (run M C t) := by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [run,ih,step_fill,run]

#print axioms fill_action
#print axioms run_fill
end Paper7.WordSimulation.MultiTape.Placement
