import Paper7.WordSimulationInstructions

/-! The forward compiler accepts a finite native shared program with explicit
input pins for each word, an explicit trace controller and priced AIG/circuit
extensions. No premise postulates a Boolean implementation of its native words. -/

namespace Paper7.WordSimulation

open Division Extra

/-- An output wire table. Every source is a fixed port, never an input-dependent
host function. The public bijection numbers the output type and the vector
contains exactly one wire reference for each numbered row. -/
structure WireTable (I O : Type) where
  count : ℕ
  number : O ≃ Fin count
  sources : Vector I count

def WireTable.get (t : WireTable I O) (j : O) := t.sources[(t.number j).val]'(t.number j).isLt

def pin (data : Vector I w) (i : Fin w) : I := data[i.val]'i.isLt

inductive Native (P : ℕ) : Type → Type → Type 1 where
  | wire {I O} (t : WireTable I O) : Native P I O
  | constant {I} (b : Bool) : Native P I Unit
  | binary {I} (truth : Bool → Bool → Bool) (i j : I) : Native P I Unit
  | literal {I w} (width : w ≤ P) (value : BitVec w) : Native P I (Fin w)
  | arith {I w} (width : w ≤ P) (op : RingOp) (l r : Vector I w) : Native P I (Fin w)
  | cmp {I w} (width : w ≤ P) (l r : Vector I w) : Native P I Unit
  | resize {I n k} (inWidth : n ≤ P) (outWidth : k ≤ P) (src : Vector I n) : Native P I (Fin k)
  | inverse {I w} (width : w ≤ P) (src : Vector I w) : Native P I (Fin w)
  | divide {I w} (width : w ≤ P) (num den : Vector I w) : Native P I (ResultPort w)
  | seq {I M O} (first : Native P I M) (second : Native P M O) : Native P I O
  | fork {I L R} (left : Native P I L) (right : Native P I R) : Native P I (L ⊕ R)
  | supplied {I O} (bitCircuit : Block I O) : Native P I O

namespace Native

def run : {I O : Type} → Native P I O → (I → Bool) → O → Bool
  | _, _, .wire t, a => a ∘ t.get
  | _, _, .constant b, _ => fun _ => b
  | _, _, .binary op i j, a => fun _ => op (a i) (a j)
  | _, _, .literal _ b, _ => bits b
  | _, _, .arith _ op l r, a => bits (op.eval (bitWord (a ∘ pin l)) (bitWord (a ∘ pin r)))
  | _, _, .cmp _ l r, a => fun _ => BitVec.ult (bitWord (a ∘ pin l)) (bitWord (a ∘ pin r))
  | _, _, @Native.resize _ _ _ k _ _ src, a => bits ((bitWord (a ∘ pin src)).setWidth k)
  | _, _, @Native.inverse _ _ w _ src, a => bits (newtonValue (bitWord (a ∘ pin src)) (Nat.clog 2 w))
  | _, _, .divide _ n d, a => divisionValue (a ∘ pin n) (a ∘ pin d)
  | _, _, .seq c d, a => d.run (c.run a)
  | _, _, .fork c d, a => Sum.elim (c.run a) (d.run a)
  | _, _, .supplied c, a => c.run a

def compile : {I O : Type} → Native P I O → Block I O
  | _, _, .wire t => .wire t.get
  | _, _, .constant b => .constant b
  | _, _, .binary op i j => .binary op i j
  | _, _, .literal _ b => WordSimulation.literal b
  | _, _, .arith _ op l r => op.block (pin l) (pin r)
  | _, _, .cmp _ l r => compare (pin l) (pin r)
  | _, _, @Native.resize _ _ _ k _ _ src => Extra.resize (pin src) k
  | _, _, @Native.inverse _ _ w _ src => (inverseCircuit w (Nat.clog 2 w)).reindex (pin src)
  | _, _, .divide _ n d => Division.divide (pin n) (pin d)
  | _, _, .seq c d => .seq c.compile d.compile
  | _, _, .fork c d => .fork c.compile d.compile
  | _, _, .supplied c => c

theorem compile_correct (c : Native P I O) (a : I → Bool) : c.compile.run a = c.run a := by
  induction c with
  | wire | constant | binary | supplied => rfl
  | literal => exact literal_run _ _
  | arith => exact RingOp.block_correct ..
  | cmp => funext j; cases j; exact compare_correct ..
  | resize => exact resize_correct ..
  | inverse => exact inverseCircuit_correct ..
  | divide => exact divide_total_correct ..
  | seq c d hc hd => simp only [compile, Block.run, run, hc, hd]
  | fork c d hc hd => simp only [compile, Block.run, run, hc, hd]

/-- Charged fields count includes wire vectors, literal bits, the four-entry
binary truth table, and every gate of any separately supplied implementation.
The structural cost for sequencing and fan-out is also charged. -/
def fields : {I O : Type} → Native P I O → ℕ
  | _, _, .wire t => t.count+1
  | _, _, .constant _ => 2
  | _, _, .binary _ _ _ => 7
  | _, _, @Native.literal _ _ w _ _ => w+1
  | _, _, @Native.arith _ _ w _ _ _ _ => 2*w+2
  | _, _, @Native.cmp _ _ w _ _ _ => 2*w+1
  | _, _, @Native.resize _ _ n k _ _ _ => n+k+1
  | _, _, @Native.inverse _ _ w _ _ => w+1
  | _, _, @Native.divide _ _ w _ _ _ => 2*w+1
  | _, _, .seq c d => c.fields+d.fields+1
  | _, _, .fork c d => c.fields+d.fields+1
  | _, _, .supplied c => c.gates+1

def limit (w : ℕ) := 120*(w+1)^2*(Nat.clog 2 w+1)

theorem limit_mono {w P : ℕ} (h : w ≤ P) : limit w ≤ limit P := by
  unfold limit
  gcongr

theorem square_le_limit (w : ℕ) : 120*(w+1)^2 ≤ limit w := by
  unfold limit
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (120*(w+1)^2) (Nat.le_add_left 1 (Nat.clog 2 w))

private theorem basic_cost {w P : ℕ} (h : w ≤ P) (op : RingOp) :
    w+w+1+op.extra w ≤ limit P := by
  apply le_trans _ ((square_le_limit w).trans (limit_mono h))
  cases op <;> simp only [RingOp.extra] <;> nlinarith

private theorem charge {n k d : ℕ} (hn : n ≤ k) (hd : 1 ≤ d) : n ≤ d*k :=
  hn.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right k hd)

theorem compile_cost (c : Native P I O) : c.compile.gates ≤ c.fields*limit P := by
  have h1 : 1 ≤ limit P := (by positivity : 0 < 120*(P+1)^2).trans_le (square_le_limit P)
  induction c with
  | wire => exact Nat.zero_le _
  | constant => exact charge h1 (by decide : 1 ≤ 2)
  | binary => exact charge h1 (by decide : 1 ≤ 7)
  | @literal I w hw b =>
    apply charge _ (Nat.succ_pos _)
    exact (show 2 ≤ 120*(P+1)^2 by nlinarith).trans (square_le_limit P)
  | @arith I w hw op l r =>
    exact charge ((op.block_cost ..).trans (basic_cost hw op)) (by dsimp [fields]; omega)
  | @cmp I w hw l r =>
    apply charge ((compare_cost ..).trans _) (Nat.succ_pos _)
    exact (show 8*w+1 ≤ 120*(w+1)^2 by nlinarith).trans ((square_le_limit w).trans (limit_mono hw))
  | resize => exact charge h1 (Nat.succ_pos _)
  | @inverse I w hw src =>
    rw [compile, Block.gates_reindex]
    refine charge ((inverseCircuit_cost ..).trans ?_) (Nat.succ_pos _)
    refine le_trans ?_ (limit_mono hw)
    unfold limit
    nlinarith [Nat.zero_le (Nat.clog 2 w*(w+1)^2)]
  | @divide I w hw a d => exact charge ((divide_cost ..).trans (limit_mono hw)) (Nat.succ_pos _)
  | supplied c =>
    change c.gates ≤ (c.gates+1)*limit P
    have h := Nat.mul_le_mul_left (c.gates+1) h1
    omega
  | seq c d hc hd | fork c d hc hd =>
    simp only [compile, Block.gates, fields, Nat.add_mul, Nat.one_mul]
    omega

end Native

structure NativeControl (P p k : ℕ) where
  halt : Fin k
  pc : Vector (Fin k) p
  address : Native P (Fin k ⊕ Fin p) (Fin p)
  execute : Native P ((Fin k ⊕ Fin p) ⊕ Fin p) (Command p k)

def NativeControl.compile (c : NativeControl P p k) : Control p k :=
  ⟨c.halt, pin c.pc, c.address.compile, c.execute.compile⟩

def nativeStep (c : NativeControl P p k) (old : Frame p k code m) : Frame p k code (m+1) :=
  let regs := fun i => old (.reg i)
  let op := lookup (regs ∘ pin c.pc) (fun j => old (.instructionDefault j)) code
    (fun j f => old (.instruction j f))
  let inputs := Sum.elim regs op
  let addr := c.address.run inputs
  let data := lookup addr (fun j => old (.memoryDefault j)) m (fun j f => old (.memory j f))
  commit c.halt old (c.execute.run (Sum.elim inputs data))

def nativeTrace (c : NativeControl P p k) (old : Frame p k code m) :
    (T : ℕ) → Frame p k code (m+T)
  | 0 => old
  | T+1 => nativeStep c (nativeTrace c old T)

theorem native_step_compiles (c : NativeControl P p k) (a : Frame p k code m) :
    step c.compile a = nativeStep c a := by
  simp only [NativeControl.compile, step, nativeStep, Native.compile_correct]

theorem native_trace_compiles (c : NativeControl P p k) (code m T : ℕ) :
    ∃ net : Block (FramePort p k code m) (FramePort p k code (m+T)),
      (∀ a, net.run a = nativeTrace c a T) ∧
      net.gates ≤ T*((code+m+T)*(5*p+2)+(c.address.fields+c.execute.fields)*Native.limit P+3*k+1) := by
  refine ⟨unroll c.compile code m T, ?_, ?_⟩
  · intro a
    rw [unroll_correct]
    induction T with
    | zero => rfl
    | succ T ih => simp only [runSteps, nativeTrace, native_step_compiles, ih]
  · refine (unroll_gates ..).trans (Nat.mul_le_mul_left _ ?_)
    simp only [NativeControl.compile, Nat.add_mul]
    have h1 := c.address.compile_cost
    have h2 := c.execute.compile_cost
    omega

end Paper7.WordSimulation

#print axioms Paper7.WordSimulation.Native.compile_correct
#print axioms Paper7.WordSimulation.Native.compile_cost
#print axioms Paper7.WordSimulation.native_trace_compiles
