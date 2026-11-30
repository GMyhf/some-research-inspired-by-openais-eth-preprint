import Paper7.CircuitLanguageTaggedStart

/-! Check the flag on the caller's physical output tape before invoking
any ordinary source verifier. Fresh tapes allow zero-tape deciders,
and the sole extra charged transition enters the underlying machine. -/
namespace Paper7.CircuitLanguages.Preparation.TaggedCallee
open Relativized WordSimulation.MultiTape ReductionLanguages

theorem enlarged (D : Decider) (x : Input) (u : ℕ) (done : D.stopped (run D.machine (D.initial x) u)) :
    let E := extended D 1
    let Z := run E.machine (E.initial x) u
    E.stopped Z ∧ Z.register E.accept=(run D.machine (D.initial x) u).register D.accept := by
  let E := extended D 1
  let T := leftLayout D.k 1
  let R := Placement.Layout.refl 2
  have path : Placement.restrict T R (run E.machine (E.initial x) u)=run D.machine (D.initial x) u :=
    (Placement.run_exact T R D.machine (E.initial x) u).trans (congrArg (fun C=>run D.machine C u) (extended_start D 1 x))
  refine ⟨(Placement.stopped_exact T R D.machine _).mpr ?_,congrArg (fun C=>C.register D.accept) path⟩
  rw [path];exact done

def checked (D : Decider) := decider (extended D 1) (Nat.succ_pos _)

theorem answered (D : Decider) (b : Bool) (w : Word) (u : ℕ)
    (done : D.stopped (run D.machine (D.initial (Fields.word w)) u)) :
    ∃t≤1+u,let R := checked D
      let S := run R.machine (R.initial (Fields.word (b::w))) t
      R.stopped S ∧ S.register R.accept=(b && (run D.machine (D.initial (Fields.word w)) u).register D.accept) := by
  let E := extended D 1
  have pos : 0<E.k := Nat.succ_pos _
  let R := decider E pos
  let C := E.initial (Fields.word w)
  let Z := run E.machine C u
  let i : Fin E.k := ⟨0,pos⟩
  obtain ⟨stop,answer⟩ := enlarged D (Fields.word w) u done
  cases b with
  | false =>
    refine ⟨0,by omega,?_⟩
    exact rejected E pos w
  | true =>
    let S := R.initial (Fields.word (true::w))
    have begin_ : run R.machine S 1=active (translated (origin i) C) := entered E pos w
    have path : run R.machine S (1+u)=active (translated (origin i) Z) := by
      rw [Sequential.run_add,begin_,simulated,local_run]
    refine ⟨1+u,le_rfl,?_⟩
    change R.stopped (run R.machine S (1+u)) ∧ (run R.machine S (1+u)).register R.accept=_
    rw [path]
    constructor
    · have rawstop : E.machine.table[code (read (translated (origin i) Z))]=none :=
        (congrArg (fun f=>E.machine.table[code f]) (seen _ _)).trans stop
      exact (commands E pos (translated (origin i) Z)).trans (congrArg (Option.map liftAction) rawstop)
    · change registers Z.register (base E.accept)=_
      simpa [registers,base] using answer

end Paper7.CircuitLanguages.Preparation.TaggedCallee
#print axioms Paper7.CircuitLanguages.Preparation.TaggedCallee.answered
