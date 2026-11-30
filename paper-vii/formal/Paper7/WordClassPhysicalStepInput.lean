import Paper7.WordClassPhysicalLayout
import Paper7.WordClassPhysicalController

noncomputable section
namespace Paper7.WordClass.Physical
open NativeDfsControl NativeDfsControl.Files
open NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation WordSimulation
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

def portNames (e:I≃Fin n) (f:Fin m→I):=List.ofFn (fun j=>(e (f j)).val)
theorem port_reads (e:I≃Fin n) (f:Fin m→I) (a:Fin n→Bool):
    (portNames e f).map (fun j=>(List.ofFn a)[j]?.getD false)=List.ofFn (a∘e∘f) := by
  apply List.ext_getElem
  · simp [portNames]
  · intro i h h';simp [portNames]

def commandPorts (p k:ℕ) : W :=
  let e:=commandEquiv p k
  pair (names (portNames e Sum.inl)) (pair (tally (e (.inr .live)).val)
    (pair (names (portNames e (fun j=>.inr (.key j)))) (names (portNames e (fun j=>.inr (.value j))))))

def stepRecord (d:ProgramFile) : W :=
  let p:=width d
  let k:=registers d
  let h:0<k:=Nat.succ_pos _
  pair (tally (ref k d.halt h).val) (pair (names (normalized k h d.pc p))
    (pair (controllerRecord p (k+p) p d.fetch)
    (pair (controllerRecord p (k+p+p) (k+(1+p+p)) d.execute) (commandPorts p k))))

theorem twoWords (a:Fin k→Bool) (b:Fin p→Bool) :
    List.ofFn (Sum.elim a b ∘finSumFinEquiv.symm)=List.ofFn a++List.ofFn b := by
  rw [List.ofFn_add]
  apply congrArg₂ List.append
  · apply congrArg List.ofFn;funext j
    change Sum.elim a b (finSumFinEquiv.symm (Fin.castAdd p j))=_
    rw [finSumFinEquiv_symm_apply_castAdd];rfl
  · apply congrArg List.ofFn;funext j
    change Sum.elim a b (finSumFinEquiv.symm (Fin.natAdd k j))=_
    rw [finSumFinEquiv_symm_apply_natAdd];rfl

theorem threeWords (a:Fin k→Bool) (b c:Fin p→Bool) :
    List.ofFn (Sum.elim (Sum.elim a b) c ∘(argsEquiv p k).symm)=(List.ofFn a++List.ofFn b)++List.ofFn c := by
  rw [←twoWords a b,←twoWords (Sum.elim a b ∘finSumFinEquiv.symm) c]
  apply congrArg List.ofFn
  funext i
  change Sum.elim (Sum.elim a b) c ((finSumFinEquiv.sumCongr (Equiv.refl _)).symm (finSumFinEquiv.symm i))=_
  cases h:finSumFinEquiv.symm i <;> simp [h]

structure Tick where
  d : ProgramFile
  c : ℕ
  m : ℕ
  old : Frame (width d) (registers d) c m

namespace Tick

def source (z:Tick):=pair (stepRecord z.d) (frameFile z.old)
def regs (z:Tick) (j:Fin (registers z.d)):=z.old (.reg j)
def pc (z:Tick):=z.regs ∘pin (wires (Nat.succ_pos _) z.d.pc (width z.d))
def instruction (z:Tick):=lookup z.pc (fun j=>z.old (.instructionDefault j)) z.c (fun j r=>z.old (.instruction j r))
def address (z:Tick):=addressAt z.d (Sum.elim z.regs z.instruction)
def data (z:Tick):=lookup z.address (fun j=>z.old (.memoryDefault j)) z.m (fun j r=>z.old (.memory j r))
def out (z:Tick):=executeAt z.d (Sum.elim (Sum.elim z.regs z.instruction) z.data)
def opFetch (z:Tick):ReadCache:=⟨_,_,z.pc,fun j=>z.old (.instructionDefault j),fun j r=>z.old (.instruction j r)⟩
def memFetch (z:Tick):ReadCache:=⟨_,_,z.address,fun j=>z.old (.memoryDefault j),fun j r=>z.old (.memory j r)⟩
def addressCall (z:Tick):ControllerCall:=⟨width z.d,registers z.d+width z.d,width z.d,z.d.fetch,Sum.elim z.regs z.instruction ∘finSumFinEquiv.symm⟩
def executeCall (z:Tick):ControllerCall:=⟨width z.d,registers z.d+width z.d+width z.d,registers z.d+(1+width z.d+width z.d),z.d.execute,Sum.elim (Sum.elim z.regs z.instruction) z.data ∘(argsEquiv _ _).symm⟩

theorem read_pc : Prints source (fun z=>List.ofFn z.pc) := by
  let f:=copy source
  exact (gather f.first.second.first f.second.first).congr (fun z=>Call.normalized_reads ..)

theorem read_instruction : Prints source (fun z=>List.ofFn z.instruction) := by
  let old:=(copy source).second
  have args:=old.second.second.first.both (read_pc.both old.second.first)
  exact args.then_ (ReadCache.run.reindex opFetch)

theorem address_ : Prints source (fun z=>List.ofFn z.address) := by
  let f:=copy source
  have a_:=f.second.first.append read_instruction
  have args:=f.first.second.second.first.both (a_.congr (fun z=>(twoWords z.regs z.instruction).symm))
  exact args.then_ (ControllerCall.run.reindex addressCall)

theorem read_data : Prints source (fun z=>List.ofFn z.data) := by
  let old:=(copy source).second
  have args:=old.second.second.second.second.both (address_.both old.second.second.second.first)
  exact args.then_ (ReadCache.run.reindex memFetch)

theorem command_ : Prints source (ControllerCall.output∘executeCall) := by
  let f:=copy source
  have a_:=(f.second.first.append read_instruction).append read_data
  have args:=f.first.second.second.second.first.both (a_.congr (fun z=>(threeWords z.regs z.instruction z.data).symm))
  exact args.then_ (ControllerCall.run.reindex executeCall)

end Tick
end Paper7.WordClass.Physical
#print axioms Paper7.WordClass.Physical.Tick.command_
