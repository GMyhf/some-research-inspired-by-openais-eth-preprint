import Paper7.CircuitOracleCounterPieces

/-! Submit the already written private query precisely when the
physical zero/error register passes. A failed test halts rejecting. -/
namespace Paper7.CircuitLanguages.Relativized.Counter
open WordSimulation.MultiTape

def guardedSubmit (i : Fin r):Code r 3:=⟨0,2,fun pc sn=>if pc=0 ∧ sn.zero i then .ask 1 2 else .stop⟩
def guardedDest (i : Fin r) (s : Data r) (A : Word→Bool):Fin 3:=
  if s.regs i=0 then if A s.word then 2 else 1 else 0

theorem guarded_end (i : Fin r) (x : ReductionLanguages.Input) (A : Word→Bool) (s : Data r):
    Ends (guardedSubmit i) x A s s (guardedDest i s A) 1:=by
  by_cases empty:s.regs i=0
  · refine ⟨1,le_rfl,?_,?_⟩
    · cases ans:A s.word <;>simp [steps,tick,guardedSubmit,guardedDest,Data.atPC,snapshot,empty,ans]
    · cases ans:A s.word <;>simp +decide [guardedSubmit,guardedDest,empty,ans]
  · exact ⟨0,by decide,by simp [steps,guardedSubmit,guardedDest,empty],by simp [guardedSubmit,guardedDest,Data.atPC,snapshot,empty]⟩

def Piece.guarded (a : Piece r) (i : Fin r):=machine (link a.code (guardedSubmit i))

theorem guarded_run {a : Piece r} {x : ReductionLanguages.Input} {A : Word→Bool} {s : Data r} {n : ℕ}
    (h : Runs a x A Data.empty s n) (i : Fin r) :
    ∃t≤n+3,let z := (a.guarded i).execute A 0 ((a.guarded i).initial x) t
      (a.guarded i).command z=.halt ∧ (a.guarded i).readout z=(decide (s.regs i=0) && A s.word) := by
  obtain ⟨pc,h⟩:=h
  obtain ⟨t,le,stopped,answer⟩:=physical_end (together h (guarded_end i x A s))
  refine ⟨t,by omega,stopped,answer.trans ?_⟩
  by_cases empty:s.regs i=0 <;>cases yes:A s.word <;>simp +decide [link,guardedSubmit,guardedDest,empty,yes]

end Paper7.CircuitLanguages.Relativized.Counter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.guarded_run

