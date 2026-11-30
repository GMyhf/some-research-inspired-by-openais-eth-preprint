import Paper7.CircuitLanguageFamilyFileMarker

namespace Paper7.CircuitLanguages.Preparation.FamilyFile.Home
open WordSimulation.MultiTape

def low : Placement.Layout 2 4:=.prefix (by decide)
def hosted (M : Machine q k 2):=Placement.machine (.refl k) low M
def layer (out : Fin k) (C : Config q k 2) (aux : ℤ→Fin 2→Bool):Config q k 4:=
  ⟨C.register,C.head,medium out C aux⟩
theorem filled (out : Fin k) (bg : Config q k 2) (C : Config q k 2) (aux : ℤ→Fin 2→Bool):
    Placement.fill (.refl k) low (layer out bg aux) C=layer out C aux:=by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,rfl,?_⟩
  funext i z h;fin_cases h <;>rfl
theorem projected (out : Fin k) (C : Config q k 2) (aux : ℤ→Fin 2→Bool):
    Placement.restrict (.refl k) low (layer out C aux)=C:=by
  rw [←filled out C C aux,Placement.restrict_fill]
theorem run_layer (M : Machine q k 2) (C : Config q k 2) (out : Fin k) (aux : ℤ→Fin 2→Bool) (u : ℕ):
    run (hosted M) (layer out C aux) u=layer out (run M C u) aux:=by
  rw [←filled out C C aux,hosted,Placement.run_fill,filled]
theorem layer_stopped (M : Machine q k 2) (C : Config q k 2) (out : Fin k) (aux : ℤ→Fin 2→Bool):
    (hosted M).table[code (read (layer out C aux))]=none ↔ M.table[code (read C)]=none:=by
  rw [hosted,Placement.stopped_exact,projected]

theorem enter (C : Config q k 2) (out : Fin k) (aux : ℤ→Fin 2→Bool) (phase : Phase) (pos : ℤ) (atHead : C.head out=pos):
    Sequential.transfer C.register (frame C out phase pos aux)=layer out C aux:=by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,rfl⟩
  funext i;by_cases h:i=out <;>simp [frame,h,atHead]
theorem leave (C : Config q k 2) (out : Fin k) (aux : ℤ→Fin 2→Bool) (phase : Phase) (pos : ℤ) (atHead : C.head out=pos):
    Sequential.transfer (glyph phase) (layer out C aux)=frame C out phase pos aux:=by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,rfl⟩
  funext i;by_cases h:i=out <;>simp [layer,h,atHead]

end Paper7.CircuitLanguages.Preparation.FamilyFile.Home
#print axioms Paper7.CircuitLanguages.Preparation.FamilyFile.Home.run_layer

