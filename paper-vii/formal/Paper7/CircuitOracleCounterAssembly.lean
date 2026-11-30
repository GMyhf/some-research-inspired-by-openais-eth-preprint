import Paper7.CircuitOracleCounterRun
import Paper7.WordMultiTapeCounterAssembly
import Paper7.WordMultiTapeCounterCopy

/-! The existing counter assembler runs on the ordinary oracle machine
with its original read-only binary source and sequential two-track query
tape. A source counter instruction accounts for one physical step. -/

namespace Paper7.CircuitLanguages.Relativized.Counter
open WordSimulation.MultiTape

def idle (q : Fin p) : Edit r p := ⟨q,.stay,fun _ => .stay,none⟩

def instruction (s : Snap r) : CounterCode.Instr (Fin p) Bool r→Event r p
  | .halt => .stop
  | .jump q => .move (idle q)
  | .inc i q => .move {(idle (r:=r) q) with counter:=fun j => if j=i then .right else .stay}
  | .dec i q => .move {(idle (r:=r) q) with counter:=fun j => if j=i then .left else .stay}
  | .ifZero i yes no => .move (idle (if s.zero i then yes else no))
  | .emit b q => .move {(idle (r:=r) q) with emit:=some b}

def arithmetic (P : CounterCode.Program (Fin p) Bool r) (first accepting : Fin p) : Code r p :=
  ⟨first,accepting,fun q snap => instruction snap (P q)⟩

def embed (z : ℤ) (s : CounterCode.State (Fin p) Bool r) : State r p :=
  ⟨s.pc,z,s.reg,s.out.reverse⟩

theorem arithmetic_tick (P : CounterCode.Program (Fin p) Bool r) (f a : Fin p)
    (x : ReductionLanguages.Input) (A : Word→Bool) (z : ℤ) (s : CounterCode.State (Fin p) Bool r) :
    tick (arithmetic P f a) x A (embed z s)=embed z (CounterCode.tick P s) := by
  cases op : P s.pc with
  | halt | jump | emit => simp [tick,arithmetic,embed,op,instruction,idle,edit,Move.nat,Move.int,Move.code,
      WordSimulation.MultiTape.displacement,emit,CounterCode.tick]
  | ifZero i yes no =>
    simp [tick,arithmetic,embed,op,instruction,idle,edit,Move.nat,Move.int,Move.code,
      WordSimulation.MultiTape.displacement,emit,CounterCode.tick,snapshot]
  | inc i q | dec i q =>
    simp [tick,arithmetic,embed,op,instruction,idle,edit,Move.int,Move.code,displacement,emit,CounterCode.tick]
    funext j
    by_cases eq : j=i <;> simp [CounterCode.update,eq,Move.nat]

theorem arithmetic_steps (P : CounterCode.Program (Fin p) Bool r) (f a : Fin p)
    (x : ReductionLanguages.Input) (A : Word→Bool) (z : ℤ) (s : CounterCode.State (Fin p) Bool r) (t : ℕ) :
    steps (arithmetic P f a) x A (embed z s) t=embed z (CounterCode.eval P s t) := by
  induction t with
  | zero => rfl
  | succ t ih => exact (congrArg (tick _ x A) ih).trans (arithmetic_tick ..)

def statement (c : CounterCode.Stmt Bool r) : Code r (2^(c.size+1)) :=
  arithmetic (CounterCode.Stmt.stream c) (c.label 0) (c.label c.size)

theorem statement_steps (c : CounterCode.Stmt Bool r) (x : ReductionLanguages.Input) (A : Word→Bool)
    (z : ℤ) (s t : CounterCode.Stmt.Store Bool r) (h : CounterCode.Stmt.Does c s n t) :
    steps (statement c) x A (embed z (s.atPC (c.label 0))) n=embed z (t.atPC (c.label c.size)) ∧
    (statement c).fetch (c.label c.size) (snapshot x (embed z (t.atPC (c.label c.size))))=.stop := by
  refine ⟨(arithmetic_steps ..).trans (congrArg (embed z) (CounterCode.Stmt.sound h _ _ _ _ c.assembled)),?_⟩
  simp [statement,arithmetic,CounterCode.Stmt.exit_op,instruction]

end Paper7.CircuitLanguages.Relativized.Counter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.statement_steps
