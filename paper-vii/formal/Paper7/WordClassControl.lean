import Paper7.WordClassBanks

/-! Finite binary files determine every original register, PC bit, controller
port, initialized instruction, initialized memory record and default. A malformed
out-of-range input projection has the specified zero value. -/

namespace Paper7.WordClass

open WordSimulation

def cellEquiv (p : ℕ) : CellPort p ≃ Fin (1+p+p) where
  toFun
    | .live => ⟨0,by omega⟩
    | .key i => ⟨i.val+1,by have h:=i.isLt;omega⟩
    | .value i => ⟨p+i.val+1,by have h:=i.isLt;omega⟩
  invFun i :=
    if z:i.val=0 then .live else if h:i.val≤p then .key ⟨i.val-1,by omega⟩
    else .value ⟨i.val-(p+1),by have h':=i.isLt;omega⟩
  left_inv i := by
    cases i with
    | live => rfl
    | key i => simp [Nat.succ_le_of_lt i.isLt]
    | value i => have hn : ¬p+i.val+1≤p := by omega
                 simp [hn]
  right_inv i := by
    by_cases z:i.val=0
    · simp [z,Fin.ext_iff]
    · by_cases h:i.val≤p <;> simp [z,h,Fin.ext_iff] <;> omega

def commandEquiv (p k : ℕ) : Command p k ≃ Fin (k+(1+p+p)) :=
  ((Equiv.refl (Fin k)).sumCongr (cellEquiv p)).trans finSumFinEquiv

def flatten (P : ℕ) (e : I ≃ Fin q) : Native P I (Fin q) := wire P q e.symm

def unpack (P : ℕ) (e : O ≃ Fin q) : Native P (Fin q) O :=
  .wire ⟨q,e,Vector.ofFn id⟩

@[simp] theorem unpack_value (P : ℕ) (e : O≃Fin q) (a : Fin q→Bool) (j : O) :
    (unpack P e).run a j=a (e j) := by simp [unpack,Native.run,WireTable.get]

def argsEquiv (p k : ℕ) : ((Fin k⊕Fin p)⊕Fin p)≃Fin (k+p+p) :=
  (finSumFinEquiv.sumCongr (Equiv.refl (Fin p))).trans finSumFinEquiv

def width (d : ProgramFile) := d.allocation.length
def registers (d : ProgramFile) := d.registers.length+1

def control (d : ProgramFile) : NativeControl (width d) (width d) (registers d) where
  halt := ref (registers d) d.halt (Nat.succ_pos _)
  pc := wires (Nat.succ_pos _) d.pc (width d)
  address := .seq (flatten _ finSumFinEquiv) (controller _ (registers d+width d) (width d) d.fetch)
  execute := .seq (flatten _ (argsEquiv _ _))
    (.seq (controller _ (registers d+width d+width d) (registers d+(1+width d+width d)) d.execute)
      (unpack _ (commandEquiv _ _)))

def origin (n : ℕ) (x : Fin n→Bool) (o : Origin) : Bool :=
  if o.1 then if h:o.2<n then x ⟨o.2,h⟩ else false else o.2!=0

def originAt (x : Fin n→Bool) (ls : List Origin) (i : ℕ) :=
  origin n x (ls[i]?.getD (false,0))

def cell (x : Fin n→Bool) (record : BankRecord) : CellPort p→Bool
  | .live => record.1
  | .key i => originAt x record.2.1 i.val
  | .value i => originAt x record.2.2 i.val

def start (d : ProgramFile) (x : Fin n→Bool) :
    Frame (width d) (registers d) d.code.length d.memory.length
  | .reg i => originAt x d.registers i.val
  | .instruction j f => cell x d.code[j] f
  | .instructionDefault i => originAt x d.defaultCode i.val
  | .memory j f => cell x d.memory[j] f
  | .memoryDefault i => originAt x d.defaultData i.val

def addressAt (d : ProgramFile) (a : Fin (registers d)⊕Fin (width d)→Bool) : Fin (width d)→Bool :=
  fun i => (runController (width d) _ _ d.fetch (a ∘ finSumFinEquiv.symm))[i]

def executeAt (d : ProgramFile) (a : (Fin (registers d)⊕Fin (width d))⊕Fin (width d)→Bool) :
    Command (width d) (registers d)→Bool :=
  fun i => (runController (width d) _ _ d.execute (a ∘ (argsEquiv _ _).symm))[(commandEquiv _ _ i)]

theorem control_datapaths (d : ProgramFile) :
    (∀a,(control d).address.run a=addressAt d a) ∧
    (∀a,(control d).execute.run a=executeAt d a) := by
  constructor <;> intro a <;> funext i
  · change (controller _ _ _ _).run ((flatten _ _).run a) i=_
    have hf : (flatten (width d) finSumFinEquiv).run a=a∘finSumFinEquiv.symm := funext (fun j=>wire_value _ _ _ a j)
    rw [hf,controller_value]; rfl
  · change (unpack _ _).run ((controller _ _ _ _).run ((flatten _ _).run a)) i=_
    have hf : (flatten (width d) (argsEquiv _ _)).run a=a∘(argsEquiv _ _).symm := funext (fun j=>wire_value _ _ _ a j)
    rw [unpack_value,hf,controller_value]; rfl

def executeStep (d : ProgramFile) (old : Frame (width d) (registers d) c m) :
    Frame (width d) (registers d) c (m+1) :=
  let regs := fun i => old (.reg i)
  let op := lookup (regs ∘ pin (wires (Nat.succ_pos _) d.pc (width d)))
    (fun j=>old (.instructionDefault j)) c (fun j f=>old (.instruction j f))
  let args := Sum.elim regs op
  let addr := addressAt d args
  let data := lookup addr (fun j=>old (.memoryDefault j)) m (fun j f=>old (.memory j f))
  commit (ref (registers d) d.halt (Nat.succ_pos _)) old (executeAt d (Sum.elim args data))

def executeTrace (d : ProgramFile) (old : Frame (width d) (registers d) c m) :
    (T : ℕ)→Frame (width d) (registers d) c (m+T)
  | 0 => old
  | T+1 => executeStep d (executeTrace d old T)

theorem correct_trace (d : ProgramFile) (old : Frame (width d) (registers d) c m) (T : ℕ) :
    nativeTrace (control d) old T=executeTrace d old T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [nativeTrace,executeTrace,ih]
    simp only [nativeStep,executeStep,(control_datapaths d).1,(control_datapaths d).2]
    rfl

def result (d : ProgramFile) (x : Fin n→Bool) (T : ℕ) (i : Fin d.outputs.length) :=
  executeTrace d (start d x) T (.reg (ref (registers d) d.outputs[i] (Nat.succ_pos _)))

end Paper7.WordClass
#print axioms Paper7.WordClass.correct_trace
