import Paper7.CircuitOraclePhysicalCall

/-! On an actual ordinary-preparation-to-oracle handoff, capture
the full separate answer-output tape and its head after a genuine
halting oracle computation. -/
namespace Paper7.CircuitLanguages.Relativized.Handoff
open WordSimulation.MultiTape Placement Sequential Preparation ReductionLanguages

theorem captured (D : Decider) (out : Fin D.k) (M : Relativized.Machine q k) (A : Word→Bool)
    (x y : Input) (n u : ℕ) (ready : D.stopped (run D.machine (D.initial x) n))
    (head : (run D.machine (D.initial x) n).head out=0)
    (cells : ∀z b,(run D.machine (D.initial x) n).tape out z b=RawWriter.sourceCell y z b)
    (stop : M.command (M.execute A 0 (M.initial y) u)=.halt) :
    ∃t≤n+1+u,let S := (call D out M).execute A 0 ((call D out M).initial x) t
      (call D out M).command S=.halt ∧ ∀i,S.head (Preparation.slot out i)=(M.execute A 0 (M.initial y) u).head i ∧
        S.tape (Preparation.slot out i)=(M.execute A 0 (M.initial y) u).tape i := by
  let E := extended D k
  let T := rightLayout out k
  let R := Placed.machine T M (separate out M)
  let C := run E.machine (E.initial x) n
  let S := transfer R.control C
  have left : E.machine.table[code (read C)]=none := by
    apply (stopped_exact (leftLayout D.k k) (Layout.refl 2) D.machine C).mpr
    rw [show C=run (Placement.machine (leftLayout D.k k) (Layout.refl 2) D.machine) (E.initial x) n from rfl,
      run_exact,extended_start]
    exact ready
  have exactInput : restrict T (Layout.refl 2) S=M.initial y := by
    have z := prepared_input D out (binary M) x (Fields.bits y) n head (by simpa only [Fields.word_bits] using cells)
    rw [Fields.word_bits] at z
    exact z
  obtain ⟨s,le,path⟩ := through E.machine E.control R A n u (fun _=>false) (E.initial x) left
  let Z := R.execute A (s+1) S u
  have restricted : restrict T (Layout.refl 2) Z=M.execute A 0 (M.initial y) u := by
    rw [show restrict T (Layout.refl 2) Z=M.execute A (s+1) (restrict T (Layout.refl 2) S) u from Placed.execute ..,exactInput]
    simpa only [Nat.zero_add] using M.later A (M.initial y) 0 (s+1) u (M.ready_initial y)
  have right : R.command Z=.halt := (Placed.stopped ..).mpr (restricted ▸ stop)
  have finished := right_stop E.machine E.control R C.register Z right
  refine ⟨s+1+u,by omega,?_⟩
  change (machine E.machine E.control R).command ((machine E.machine E.control R).execute A 0
    (leftState (fun _=>false) (E.initial x)) (s+1+u))=.halt ∧ _
  rw [path]
  refine ⟨finished.1,?_⟩
  intro i
  have atHead:=congrArg (fun C : Config q k 2=>C.head i) restricted
  have atTape:=congrArg (fun C : Config q k 2=>C.tape i) restricted
  let Rz:=(machine E.machine E.control R).execute A 0 (leftState (fun _=>false) (E.initial x)) (s+1+u)
  change Rz.head (Preparation.slot out i)=_ ∧ Rz.tape (Preparation.slot out i)=_
  dsimp only [Rz];rw [path]
  exact ⟨atHead,atTape⟩

end Paper7.CircuitLanguages.Relativized.Handoff
#print axioms Paper7.CircuitLanguages.Relativized.Handoff.captured
