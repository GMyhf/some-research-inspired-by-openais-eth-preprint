import Paper7.WordMultiTapeFlattenedInput

namespace Paper7.WordSimulation.MultiTape.FlattenedInput
open CounterCode.Stmt.Emitter ScatteredInput

def config (ctrl : Fin q→Bool) (source : Fin k) (put : Option X→Fin B→Bool) (xs : List X):Config q k B:=
  ⟨ctrl,fun _=>0,fun i z h=>if i=source then put (CounterCode.Fold.disk xs z) h else false⟩

theorem gathered (ctrl : Fin q→Bool) (source : Fin k) (put : Option X→Fin B→Bool)
    (blank : put none=fun _=>false) (xs : List X) (L : Term d) (v : Fin d→ℕ) (size : L.eval v=xs.length) :
    state ctrl (evaluated (fields source L) v) (raw (fun x=>put (some x)) xs)=config ctrl source put xs:=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,rfl,?_⟩
  funext i z h
  change ScatteredInput.media (evaluated (fields source L) v) (raw (fun x=>put (some x)) xs) i z h=
    if i=source then put (CounterCode.Fold.disk xs z) h else false
  simp only [ScatteredInput.media,evaluated,fields]
  by_cases same:i=source
  · rw [if_pos same,if_pos same]
    simp only [Option.map_some,Option.getD_some,ScatteredInput.Field.values,Term.eval,size]
    exact field put blank xs h z
  · rw [if_neg same,if_neg same];rfl

#print axioms gathered
end Paper7.WordSimulation.MultiTape.FlattenedInput
