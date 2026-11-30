import Paper7.WordMemoryProcessorStage

/-! The full predicted-response processor unrolling and sorted-memory verifier
share the actual issued fields. A single accepting canonical response vector
and the final register value agree with direct physical execution. -/
namespace Paper7.WordSimulation.PackedLog
open Arithmetic

abbrev TraceIn (s B n : ℕ) := Fin s ⊕ (Fin n × Fin B)
abbrev TraceOut (s b B n : ℕ) := Fin s ⊕ ((Fin n × SourcePin b B) ⊕ Unit)
abbrev Mid (s b B n : ℕ) := TraceIn s B (n+1) ⊕ StepOut s b B

def headPins (s B n : ℕ) : Fin s ⊕ Fin B → TraceIn s B (n+1) :=
  Sum.elim Sum.inl (fun i => .inr (0,i))

def tailPins (s b B n : ℕ) : TraceIn s B n → Mid s b B n :=
  Sum.elim (fun i => .inr (.inl i)) (fun z => .inl (.inr (z.1.succ,z.2)))

def collect (s b B n : ℕ) : Block (Mid s b B n ⊕ TraceOut s b B n) (TraceOut s b B (n+1)) :=
  let ok := Block.binary (· && ·) (.inl (.inr (.inr (.inr ())))) (.inr (.inr (.inr ())))
  (Block.fork (.wire (fun z => z)) ok).project (fun z => match z with
    | .inl r => .inl (.inr (.inl r))
    | .inr (.inr ()) => .inr ()
    | .inr (.inl (i,p)) => Fin.cases (.inl (.inl (.inr (.inr (.inl p)))))
        (fun j => .inl (.inr (.inr (.inl (j,p))))) i)

def cpu (c : Processor s b B) : (n : ℕ) → Block (TraceIn s B n) (TraceOut s b B n)
  | 0 => (Block.fork (.wire (fun i => Sum.inl i)) (.constant true)).project (fun z => match z with
      | .inl i => .inl i | .inr (.inr ()) => .inr () | .inr (.inl (j,_)) => Fin.elim0 j)
  | n+1 =>
    ((stage c).reindex (headPins s B n)).thread
      (((cpu c n).reindex (tailPins s b B n)).thread (collect s b B n))

def traceInput (v : State s) (r : Fin n → BitVec B) : TraceIn s B n → Bool :=
  Sum.elim v (fun z => bits (r z.1) z.2)

def stateOf (out : TraceOut s b B n → Bool) : State s := fun i => out (.inl i)
def logOf (out : TraceOut s b B n → Bool) :=
  actions (fun z => out (.inr (.inl z)))
def cleanOf (out : TraceOut s b B n → Bool) := out (.inr (.inr ()))

theorem cpu_correct (c : Processor s b B) (n : ℕ) (v : State s) (r : Fin n → BitVec B) :
    let out := (cpu c n).run (traceInput v r)
    let expected := predicted c v (List.ofFn r)
    stateOf out = expected.finalState ∧ logOf out = expected.rows ∧ cleanOf out = expected.clean := by
  induction n generalizing v with
  | zero => exact ⟨rfl,by simp [logOf,actions,predicted],rfl⟩
  | succ n ih =>
    let input := traceInput v r
    let proc := (stage c).run (stageInput v (r 0))
    let m := Sum.elim input proc
    let tail := (cpu c n).run (traceInput (next c v (r 0)) (fun i => r i.succ))
    let out := (collect s b B n).run (Sum.elim m tail)
    have first : input ∘ headPins s B n = stageInput v (r 0) := by
      funext z
      cases z <;> rfl
    obtain ⟨regs,row,good⟩ := stage_spec c v (r 0)
    have routed : m ∘ tailPins s b B n = traceInput (next c v (r 0)) (fun i => r i.succ) := by
      funext z
      cases z with
      | inl i => exact congrFun regs i
      | inr z => rfl
    have allOut : (cpu c (n+1)).run input = out := by
      simp only [cpu,Block.run_thread,Block.run_reindex,first]
      change (collect s b B n).run (Sum.elim m ((cpu c n).run (m ∘ tailPins s b B n))) = _
      rw [routed]
    obtain ⟨tState,tRows,tClean⟩ := ih (next c v (r 0)) (fun i => r i.succ)
    change stateOf ((cpu c (n+1)).run input) = _ ∧ logOf ((cpu c (n+1)).run input) = _ ∧ _
    rw [allOut,List.ofFn_succ]
    refine ⟨tState,?_,?_⟩
    · rw [logOf,actions,List.ofFn_succ]
      change rawAction (fun p => proc (.inr (.inl p))) :: logOf tail = _
      rw [row,tRows]
      rfl
    · change (proc (.inr (.inr ())) && cleanOf tail) = _
      exact congrArg₂ Bool.and good tClean

theorem cpu_cost (c : Processor s b B) (n : ℕ) :
    (cpu c n).gates = 1+n*(c.issue.gates+c.advance.gates+4*B+4) := by
  induction n with
  | zero => simp [cpu,Block.gates]
  | succ n ih =>
    simp only [cpu,Block.gates_thread,Block.gates_reindex,stage_cost,collect,Block.gates_project,
      Block.gates,ih]
    ring

/-- Register outputs and the acceptance bit come from the same execution.
The memory checker receives exactly the issued rows of this circuit. -/
def witnessCircuit (c : Processor s b B) (n : ℕ) : Block (TraceIn s B n) (Fin s ⊕ Unit) :=
  .seq (cpu c n) (((sourceBlock b B n).reindex (fun z => Sum.inr (Sum.inl z))).thread
    ((Block.fork (.wire (fun i => Sum.inl (Sum.inl i)))
      (.binary (· && ·) (.inl (.inr (.inr ()))) (.inr ()) )).project (fun z => z)))

theorem witnessCircuit_correct (c : Processor s b B) (n : ℕ) (v : State s) (r : Fin n → BitVec B) :
    let o := (witnessCircuit c n).run (traceInput v r)
    (o (.inr ()) = true ↔ List.ofFn r = (execute c v (fun _ => 0) n).replies) ∧
      (o (.inr ()) = true → (fun i => o (.inl i)) = (execute c v (fun _ => 0) n).finalState) := by
  let out := (cpu c n).run (traceInput v r)
  obtain ⟨state,log,clean⟩ := cpu_correct c n v r
  have ok := sourceBlock_correct (fun z => out (.inr (.inl z)))
  change _ ↔ ordinary (fun _ => 0) (logOf out) = true at ok
  have memory : (sourceBlock b B n).run (fun z => out (.inr (.inl z))) () =
      ordinary (fun _ => 0) (logOf out) := Bool.eq_iff_iff.mpr ok
  have pred := predicted_unique c v (fun _ => 0) (List.ofFn r)
  rw [List.length_ofFn] at pred
  have result : ((witnessCircuit c n).run (traceInput v r) (.inr ()) = true) ↔
      List.ofFn r = (execute c v (fun _ => 0) n).replies := by
    change (cleanOf out && (sourceBlock b B n).run (fun z => out (.inr (.inl z))) ()) = true ↔ _
    rw [memory,log,clean]
    exact pred
  refine ⟨result,fun yes => ?_⟩
  change stateOf out = _
  rw [state,result.mp yes,output_of_execution]

theorem witnessCircuit_cost (c : Processor s b B) (n : ℕ) :
    (witnessCircuit c n).gates = (sourceBlock b B n).gates+n*(c.issue.gates+c.advance.gates+4*B+4)+2 := by
  simp only [witnessCircuit,Block.gates,Block.gates_thread,Block.gates_reindex,cpu_cost,Block.gates_project]
  omega

end Paper7.WordSimulation.PackedLog
#print axioms Paper7.WordSimulation.PackedLog.witnessCircuit_correct
#print axioms Paper7.WordSimulation.PackedLog.witnessCircuit_cost
