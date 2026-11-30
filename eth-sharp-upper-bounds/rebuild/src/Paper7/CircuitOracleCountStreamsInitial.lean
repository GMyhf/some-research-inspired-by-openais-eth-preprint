import Paper7.CircuitOracleCountStreamsRun

/-! Start the query, count-output and work tapes from the original raw
input representation. The one setup transition places each permanent
counter sentinel. The additional result tape is initially blank. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.Streams
open WordSimulation.MultiTape

theorem raw_cells (M : Relativized.Machine q k) (x : Input) (j : Fin k) (z : ℤ) (b : Fin 2) :
    (M.initial x).tape j z b=if j.val=0 then RawWriter.sourceCell x z b else false := by
  by_cases eq : j.val=0
  · simp [Machine.initial,WordSimulation.MultiTape.initial,initialCell,RawWriter.sourceCell,Machine.source,seedValue,eq]
    split_ifs <;> simp_all
  · simp [Machine.initial,WordSimulation.MultiTape.initial,initialCell,Machine.source,seedValue,eq]

theorem raw (c : Code r p) (x : Input) :
    (machine c).initial x=headTape ((Counter.machine c).initial x) false [] := by
  apply ReductionLanguages.config_ext
  · rfl
  · funext j
    refine Fin.lastCases ?_ (fun i=>?_) j <;> simp [headTape,Machine.initial,WordSimulation.MultiTape.initial]
  · funext j z b
    rw [raw_cells]
    refine Fin.lastCases ?_ (fun i=>?_) j
    · simp [headTape,outTape,T,TapeCount]
    · simp [headTape,raw_cells]

theorem initialized (c : Code r p) (x : Input) (A : Word→Bool) :
    (machine c).tick A 0 ((machine c).initial x)=active x (zeroState c) [] := by
  let C := (Counter.machine c).initial x
  let E := headTape C false []
  have base : (Counter.machine c).command C=.localOp (prepare c (read C)) := by
    rw [Counter.command,Counter.select]
    rfl
  have phys : applyAction (prepare c (read C)) C=physical x (zeroState c) := by
    have h := Counter.initialized c x A
    change (Counter.machine c).tick A 0 C=_ at h
    rw [Machine.tick,base] at h
    exact h
  have code_ : (machine c).command E=.localOp (idle (read E) (prepare c (read C))) := by
    apply (dispatch ..).trans
    have off : read E (.inl (Fin.last _))=false := by simp [E,headTape,WordSimulation.MultiTape.read]
    have op := (Counter.command c C).symm.trans base
    simp only [choose,off,Bool.false_eq_true,if_false]
    rw [show subset (read E)=read C from observed ..,op]
  rw [raw]
  change (machine c).tick A 0 E=_
  rw [Machine.tick,code_]
  exact (local_apply ..).trans (congrArg (fun a=>headTape a false []) phys)

end Paper7.CircuitLanguages.Relativized.Counter.Streams
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Streams.initialized
