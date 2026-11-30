import Paper7.WordMultiTapePlacedState

/-! A placed subroutine can start on the already-existing large
configuration whenever its visible portion agrees with its initial
state. All other tapes and tracks keep their actual background. -/
namespace Paper7.WordSimulation.MultiTape.Placement

theorem fill_restrict (p : Layout k K) (b : Layout B A) (C : Config q K A) :
    fill p b C (restrict p b C)=C:=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext j;cases h:p.lookup j with
    | none=>rfl
    | some i=>simp [restrict,p.slot_lookup j i h]
  · funext j z h
    cases t:p.lookup j with
    | none=>rfl
    | some i=>
      cases u:b.lookup h with
      | none=>rfl
      | some l=>simp [restrict,p.slot_lookup j i t,b.slot_lookup h l u]

theorem resume (p : Layout k K) (b : Layout B A) (M : Machine q k B) (C : Config q K A)
    (initial : restrict p b C=S) (computed : run M S t=T) :
    run (machine p b M) C t=fill p b C T:=by
  have start : fill p b C S=C:=initial ▸ fill_restrict p b C
  calc
    run (machine p b M) C t=run (machine p b M) (fill p b C S) t:=congrArg (fun U=>run (machine p b M) U t) start.symm
    _=fill p b C (run M S t):=run_fill ..
    _=fill p b C T:=congrArg (fill p b C) computed

end Paper7.WordSimulation.MultiTape.Placement
#print axioms Paper7.WordSimulation.MultiTape.Placement.resume
