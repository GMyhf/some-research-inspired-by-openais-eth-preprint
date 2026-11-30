import Paper7.CircuitOraclePhysicalRun
import Paper7.CircuitLanguagePhysicalPreimage

/-! A physically prepared ordinary output is handed to an arbitrary
fixed oracle solver. Its separate real query port maps to fresh tapes
and the oracle is identical in every phase of the execution. -/
namespace Paper7.CircuitLanguages.Relativized.Handoff
open WordSimulation.MultiTape Placement Sequential Preparation ReductionLanguages

theorem separate (out : Fin k) (M : Relativized.Machine q r) : ((rightLayout out r).slot M.port).val≠0 := by
  change (Preparation.slot out M.port).val≠0
  simp [Preparation.slot,M.separate]

def call (D : Decider) (out : Fin D.k) (M : Relativized.Machine q k) :=
  machine (extended D k).machine D.control (Placed.machine (rightLayout out k) M (separate out M))

theorem called (D : Decider) (out : Fin D.k) (M : Relativized.Machine q k) (A : Word→Bool)
    (x y : Input) (n u : ℕ) (ready : D.stopped (run D.machine (D.initial x) n))
    (head : (run D.machine (D.initial x) n).head out=0)
    (cells : ∀z b,(run D.machine (D.initial x) n).tape out z b=RawWriter.sourceCell y z b)
    (stop : M.command (M.execute A 0 (M.initial y) u)=.halt) :
    ∃t≤n+1+u,let S := (call D out M).execute A 0 ((call D out M).initial x) t
      (call D out M).command S=.halt ∧ (call D out M).readout S=M.readout (M.execute A 0 (M.initial y) u) := by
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
  change (machine E.machine E.control R).readout ((machine E.machine E.control R).execute A 0
    (leftState (fun _=>false) (E.initial x)) (s+1+u))=_
  rw [path,finished.2,Machine.readout,right,Machine.readout,stop]
  exact congrArg (fun m : Config q k 2=>m.register M.accept) restricted

theorem preimage {D : Decider} {out : Fin D.k} {M : Relativized.Machine q k} {A : Word→Bool}
    {f : Input→Input} {P W : ℕ→ℕ} {L : Language}
    (prep : PrintsWithin D out f P)
    (target : ∀x,∃t≤W x.1,let S := M.execute A 0 (M.initial (f x)) t
      M.command S=.halt ∧ (M.readout S=true ↔ L x)) :
    Relativized.DecidesWithin (call D out M) A L (fun n=>P n+1+W n) := by
  intro x
  obtain ⟨n,N,ready,head,cells⟩ := prep x
  obtain ⟨u,U,stop,ok⟩ := target x
  obtain ⟨t,fee,halt,answer⟩ := called D out M A x (f x) n u ready head cells stop
  exact ⟨t,by change t≤P x.1+1+W x.1;omega,halt,(congrArg (fun b : Bool=>b=true) answer).to_iff.trans ok⟩

end Paper7.CircuitLanguages.Relativized.Handoff
#print axioms Paper7.CircuitLanguages.Relativized.Handoff.preimage
