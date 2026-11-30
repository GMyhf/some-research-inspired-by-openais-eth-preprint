import Paper7.WordSimulation

/-! Synchronous execution with charged instruction fetch, an exponentially large
possible address space, finite initialized records, duplicate-address writes,
conditional control and early halting. The instruction datapath consists of
explicit fan-in-two circuits, whose gate counts enter the bound. -/

namespace Paper7.WordSimulation

namespace Block

variable {I O P : Type}

def thread (c : Block I P) (d : Block (I ⊕ P) O) : Block I O := .seq c.retain d

def reindex (c : Block P O) (f : P → I) : Block I O := .seq (.wire f) c

@[simp] theorem run_thread (c : Block I P) (d : Block (I ⊕ P) O) (a : I → Bool) :
    (c.thread d).run a = d.run (Sum.elim a (c.run a)) := rfl
@[simp] theorem gates_thread (c : Block I P) (d : Block (I ⊕ P) O) :
    (c.thread d).gates = c.gates + d.gates := by simp [thread, gates]
@[simp] theorem run_reindex (c : Block P O) (f : P → I) (a : I → Bool) :
    (c.reindex f).run a = c.run (a ∘ f) := rfl
@[simp] theorem gates_reindex (c : Block P O) (f : P → I) :
    (c.reindex f).gates = c.gates := by simp [reindex, gates]

end Block

/-- The program table and the initialized/written data are individually charged.
The two stored default words make uninitialized reads total. -/
inductive FramePort (p k code m : ℕ) where
  | reg (i : Fin k)
  | instruction (j : Fin code) (f : CellPort p)
  | instructionDefault (i : Fin p)
  | memory (j : Fin m) (f : CellPort p)
  | memoryDefault (i : Fin p)

abbrev Frame (p k code m : ℕ) := FramePort p k code m → Bool
abbrev Command (p k : ℕ) := Fin k ⊕ CellPort p

structure Control (p k : ℕ) where
  halt : Fin k
  pc : Fin p → Fin k
  address : Block (Fin k ⊕ Fin p) (Fin p)
  execute : Block ((Fin k ⊕ Fin p) ⊕ Fin p) (Command p k)

/-- Freeze every register on a pre-existing halt. An attempted write on such
a step has its live bit cleared and thus cannot change any future lookup. -/
def commit (halt : Fin k) (old : Frame p k code m) (out : Command p k → Bool) :
    Frame p k code (m+1)
  | .reg i => if old (.reg halt) then old (.reg i) else out (.inl i)
  | .instruction j f => old (.instruction j f)
  | .instructionDefault i => old (.instructionDefault i)
  | .memoryDefault i => old (.memoryDefault i)
  | .memory j f => Fin.cases
      (match f with
       | .live => !(old (.reg halt)) && out (.inr .live)
       | .key i => out (.inr (.key i))
       | .value i => out (.inr (.value i)))
      (fun oldj => old (.memory oldj f)) j

/-- Independent source semantics: fetch program by PC, compute a word address,
read the latest live matching value, then execute and commit. -/
def step (control : Control p k) (old : Frame p k code m) : Frame p k code (m+1) :=
  let r := fun i => old (.reg i)
  let op := lookup (r ∘ control.pc) (fun j => old (.instructionDefault j)) code
    (fun j f => old (.instruction j f))
  let inputs := Sum.elim r op
  let q := control.address.run inputs
  let data := lookup q (fun j => old (.memoryDefault j)) m (fun j f => old (.memory j f))
  commit control.halt old (control.execute.run (Sum.elim inputs data))

/-- Every carried wire is reused directly; only register selection and write
validity need gates. -/
def commitBlock {I : Type} (halt : Fin k) (old : FramePort p k code m → I)
    (out : Command p k → I) : Block I (FramePort p k code (m+1)) :=
  let regs := Block.muxVector (old (.reg halt)) (fun i => old (.reg i)) (fun i => out (.inl i))
  let live := Block.binary (fun a b => !a && b) (old (.reg halt)) (out (.inr .live))
  let bundle := Block.fork (Block.fork regs live) (.wire id)
  bundle.project fun port => match port with
    | .reg i => .inl (.inl i)
    | .instruction j f => .inr (old (.instruction j f))
    | .instructionDefault i => .inr (old (.instructionDefault i))
    | .memoryDefault i => .inr (old (.memoryDefault i))
    | .memory j f => Fin.cases
      (match f with
       | .live => .inl (.inr ())
       | .key i => .inr (out (.inr (.key i)))
       | .value i => .inr (out (.inr (.value i))))
      (fun oldj => .inr (old (.memory oldj f))) j

@[simp] theorem commitBlock_correct {I : Type} (halt : Fin k) (old : FramePort p k code m → I)
    (out : Command p k → I) (a : I → Bool) :
    (commitBlock halt old out).run a = commit halt (a ∘ old) (a ∘ out) := by
  funext z
  cases z with
  | reg i => simp [commitBlock, commit, Block.run]
  | instruction j f => rfl
  | instructionDefault i => rfl
  | memoryDefault i => rfl
  | memory j f =>
    refine Fin.cases ?_ (fun j => ?_) j
    · cases f <;> rfl
    · rfl

@[simp] theorem commitBlock_gates {I : Type} (halt : Fin k) (old : FramePort p k code m → I)
    (out : Command p k → I) : (commitBlock halt old out).gates = 3*k+1 := by
  simp [commitBlock, Block.gates]

/-- Intermediate wire bundles contain the old frame, fetched word, computed
address and memory response. The execute output is shared by all destinations. -/
def stepBlock (control : Control p k) (code m : ℕ) :
    Block (FramePort p k code m) (FramePort p k code (m+1)) :=
  let fetch := search (fun j => .reg (control.pc j)) FramePort.instructionDefault code
    FramePort.instruction
  let addr := control.address.reindex (Sum.elim (fun i => .inl (.reg i)) Sum.inr)
  let read := search Sum.inr (fun j => .inl (.inl (.memoryDefault j))) m
    (fun j f => .inl (.inl (.memory j f)))
  let args := Sum.elim (Sum.elim (fun i => .inl (.inl (.inl (.reg i))))
    (fun j => .inl (.inl (.inr j)))) Sum.inr
  let exe := control.execute.reindex args
  let finish := commitBlock control.halt (fun i => .inl (.inl (.inl (.inl i)))) Sum.inr
  fetch.thread (addr.thread (read.thread (exe.thread finish)))

@[simp] theorem search_function {I : Type} (q fallback : Fin p → I) (m : ℕ)
    (cells : Fin m → CellPort p → I) (a : I → Bool) :
    (search q fallback m cells).run a = lookup (a ∘ q) (a ∘ fallback) m (fun i => a ∘ cells i) :=
  funext (search_correct q fallback m cells a)

private theorem routed_pair {A B C X : Type} (a : A → X) (b : B → X) (r : C → A) :
    Sum.elim a b ∘ Sum.elim (fun j => Sum.inl (r j)) Sum.inr = Sum.elim (a ∘ r) b := by
  funext z
  cases z <;> rfl

theorem stepBlock_correct (control : Control p k) (old : Frame p k code m) :
    (stepBlock control code m).run old = step control old := by
  simp only [stepBlock, Block.run_thread, Block.run_reindex, commitBlock_correct, search_function, routed_pair]
  unfold step
  apply congrArg (commit control.halt old)
  apply congrArg control.execute.run
  funext z
  cases z with
  | inl z => cases z <;> rfl
  | inr z => rfl

@[simp] theorem stepBlock_gates (control : Control p k) (code m : ℕ) :
    (stepBlock control code m).gates =
      (code+m)*(5*p+2)+control.address.gates+control.execute.gates+3*k+1 := by
  simp only [stepBlock, Block.gates_thread, Block.gates_reindex, search_gates, commitBlock_gates]
  ring

def runSteps (control : Control p k) (old : Frame p k code m) :
    (T : ℕ) → Frame p k code (m+T)
  | 0 => old
  | T+1 => step control (runSteps control old T)

def unroll (control : Control p k) (code m : ℕ) : (T : ℕ) →
    Block (FramePort p k code m) (FramePort p k code (m+T))
  | 0 => .wire id
  | T+1 => .seq (unroll control code m T) (stepBlock control code (m+T))

theorem unroll_correct (control : Control p k) (old : Frame p k code m) (T : ℕ) :
    (unroll control code m T).run old = runSteps control old T := by
  induction T with
  | zero => rfl
  | succ T ih => simp only [unroll, Block.run, ih, stepBlock_correct, runSteps]

theorem unroll_gates (control : Control p k) (code m T : ℕ) :
    (unroll control code m T).gates ≤ T*((code+m+T)*(5*p+2)+control.address.gates+
      control.execute.gates+3*k+1) := by
  induction T with
  | zero => simp [unroll, Block.gates]
  | succ T ih =>
    simp only [unroll, Block.gates, stepBlock_gates]
    calc
      _ ≤ T*((code+m+T)*(5*p+2)+control.address.gates+control.execute.gates+3*k+1) +
          ((code+(m+T))*(5*p+2)+control.address.gates+control.execute.gates+3*k+1) :=
        Nat.add_le_add_right ih _
      _ = (T+1)*((code+m+T)*(5*p+2)+control.address.gates+control.execute.gates+3*k+1) := by ring
      _ ≤ _ := by gcongr; omega

end Paper7.WordSimulation

#print axioms Paper7.WordSimulation.commitBlock_correct
#print axioms Paper7.WordSimulation.commitBlock_gates
#print axioms Paper7.WordSimulation.stepBlock_correct
#print axioms Paper7.WordSimulation.stepBlock_gates
#print axioms Paper7.WordSimulation.unroll_correct
#print axioms Paper7.WordSimulation.unroll_gates
