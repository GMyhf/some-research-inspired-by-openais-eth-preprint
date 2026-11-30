import Paper7.WordClassControl
import Paper7.WordClassCosts

namespace Paper7.WordClass

open WordSimulation

def readOrigin (ls : List Origin) (i : ℕ) : Origin := ls[i]?.getD (false,0)

def cellOrigin (record : BankRecord) : CellPort p→Origin
  | .live => (false,record.1.toNat)
  | .key j => readOrigin record.2.1 j.val
  | .value j => readOrigin record.2.2 j.val

def initialOrigin (d : ProgramFile) :
    FramePort (width d) (registers d) d.code.length d.memory.length → Origin
  | .reg i => readOrigin d.registers i.val
  | .instruction j f => cellOrigin d.code[j] f
  | .instructionDefault i => readOrigin d.defaultCode i.val
  | .memory j f => cellOrigin d.memory[j] f
  | .memoryDefault i => readOrigin d.defaultData i.val

def initTarget (n : ℕ) (o : Origin) : Unit ⊕ (Unit ⊕ Fin n) :=
  if o.1 then if h:o.2<n then .inr (.inr ⟨o.2,h⟩) else .inl ()
  else if o.2=0 then .inl () else .inr (.inl ())

def prepare (d : ProgramFile) (n : ℕ) :
    Block (Fin n) (FramePort (width d) (registers d) d.code.length d.memory.length) :=
  (Block.fork (.constant false) (.fork (.constant true) (.wire id))).project
    (initTarget n ∘ initialOrigin d)

theorem prepare_correct (d : ProgramFile) (x : Fin n→Bool) : (prepare d n).run x=start d x := by
  have first (o : Origin) : Sum.elim (fun _=>false) (Sum.elim (fun _=>true) x) (initTarget n o)= origin n x o := by
    by_cases f:o.1
    · by_cases h:o.2<n <;> simp [initTarget,origin,f,h]
    · by_cases z:o.2=0 <;> simp [initTarget,origin,f,z]
  have entry (r : BankRecord) (f : CellPort (width d)) : origin n x (cellOrigin r f)=cell x r f := by
    cases f with
    | live => cases b:r.1 <;> simp [cellOrigin,origin,cell,b]
    | key | value => rfl
  funext z
  change Sum.elim (fun _=>false) (Sum.elim (fun _=>true) x) (initTarget n (initialOrigin d z))=_
  rw [first]
  cases z with
  | reg | instructionDefault | memoryDefault => rfl
  | instruction | memory => exact entry ..

def compiled (d : ProgramFile) (n T : ℕ) : Block (Fin n) (Fin d.outputs.length) :=
  (.seq (prepare d n) (unroll (control d).compile d.code.length d.memory.length T) : Block _ _).project
   (fun i => FramePort.reg (ref (registers d) d.outputs[i] (Nat.succ_pos _)))

theorem bit_output (d : ProgramFile) (x : Fin n→Bool) (T : ℕ) (i : Fin d.outputs.length) :
    (compiled d n T).run x i=result d x T i := by
  have sim (old : Frame (width d) (registers d) d.code.length d.memory.length) :
      runSteps (control d).compile old T=nativeTrace (control d) old T := by
    induction T with
    | zero => rfl
    | succ j ih => simp only [runSteps,nativeTrace,native_step_compiles,ih]
  simp only [compiled,Block.run_project,Block.run,prepare_correct,unroll_correct,sim,correct_trace,result]

theorem control_cost (d : ProgramFile) :
    (control d).address.compile.gates+(control d).execute.compile.gates ≤
      2+(d.fetch.body.length+d.execute.body.length)*Native.limit (width d) := by
  have f := controller_gates (width d) (registers d+width d) (width d) d.fetch
  have e := controller_gates (width d) (registers d+width d+width d)
    (registers d+(1+width d+width d)) d.execute
  change 0+(controller _ _ _ _).compile.gates+(0+((controller _ _ _ _).compile.gates+0))≤_
  rw [Nat.add_mul]
  omega

def traceBill (d : ProgramFile) (T : ℕ) := 2+T*((d.code.length+d.memory.length+T)*(5*width d+2)+
  (2+(d.fetch.body.length+d.execute.body.length)*Native.limit (width d))+3*registers d+1)

theorem bit_gates (d : ProgramFile) (n T : ℕ) : (compiled d n T).gates≤traceBill d T := by
  have hu := unroll_gates (control d).compile d.code.length d.memory.length T
  have hc := control_cost d
  change 2+_≤2+_
  apply Nat.add_le_add_left
  apply hu.trans
  apply Nat.mul_le_mul_left
  dsimp only [NativeControl.compile] at *
  omega

end Paper7.WordClass
#print axioms Paper7.WordClass.bit_output
#print axioms Paper7.WordClass.bit_gates
