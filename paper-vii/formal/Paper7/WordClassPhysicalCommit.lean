import Paper7.WordClassPhysicalStepInput

noncomputable section
namespace Paper7.WordClass.Physical
open NativeDfsControl NativeDfsControl.Files
open NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation WordSimulation
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

theorem frames_append (x y:List W):FoldFiles.frames (x++y)=FoldFiles.frames x++FoldFiles.frames y := by
  induction x with
  | nil=>rfl
  | cons b bs ih=>simp [FoldFiles.frames,ih,Files.pair,Relativized.Counter.Tagged.pairWord,List.append_assoc]

theorem current_cache (v:Cell p) (old:Fin m→Cell p):
    cacheFile (m+1) (Fin.cases v old)=cacheFile m old++pair (cellFile v) [] := by
  simp [cacheFile,cellList,List.ofFn_succ,List.reverse_cons,frames_append,FoldFiles.frames]

namespace Tick

def halt (z:Tick):=z.regs (ref (registers z.d) z.d.halt (Nat.succ_pos _))
def commandBits (z:Tick):=List.ofFn (z.out ∘(commandEquiv (width z.d) (registers z.d)).symm)
def newCell (z:Tick) : Cell (width z.d)
  | .live=> !z.halt && z.out (.inr .live)
  | .key i=>z.out (.inr (.key i))
  | .value i=>z.out (.inr (.value i))

theorem command_tape : Prints source commandBits := by
  apply command_.congr
  intro z
  unfold commandBits ControllerCall.output out executeAt executeCall
  apply congrArg List.ofFn
  funext j
  simp [Function.comp_def]

theorem ports (z:Tick) (f:Fin t→Command (width z.d) (registers z.d)):
    (portNames (commandEquiv _ _) f).map (fun i=>z.commandBits[i]?.getD false)=List.ofFn (z.out∘f) := by
  unfold commandBits
  rw [port_reads]
  apply congrArg List.ofFn
  funext j;exact congrArg z.out ((commandEquiv _ _).symm_apply_apply (f j))

theorem halted_ : Flag source halt := by
  let s:=copy source
  exact digit (x:=regs) s.second.first (fun z=>ref (registers z.d) z.d.halt (Nat.succ_pos _)) s.first.first

theorem saved_formula (z:Tick) :
    frameFile (executeStep z.d z.old)=
      pair (if z.halt then List.ofFn z.regs else List.ofFn (fun j=>z.out (.inl j)))
       (pair (List.ofFn (fun i=>z.old (.instructionDefault i)))
        (pair (cacheFile z.c (fun j f=>z.old (.instruction j f)))
         (pair (List.ofFn (fun i=>z.old (.memoryDefault i)))
          (cacheFile z.m (fun j f=>z.old (.memory j f))++pair (cellFile z.newCell) [])))) := by
  let step:=commit (ref (registers z.d) z.d.halt (Nat.succ_pos _)) z.old z.out
  have mem:(fun j f=>step (.memory j f))=Fin.cases z.newCell (fun j f=>z.old (.memory j f)) := by
    funext j;refine Fin.cases ?_ (fun i=>?_) j
    · funext f;cases f <;> rfl
    · rfl
  change frameFile step=_
  unfold frameFile
  rw [mem,current_cache]
  cases h:z.halt <;> simp only [Bool.false_eq_true,if_false,if_true] <;> congr 1 <;>
    apply congrArg List.ofFn <;> funext j <;> change (if z.halt then z.regs j else z.out (.inl j))=_ <;> rw [h] <;> rfl

theorem run : Prints source (fun z=>frameFile (executeStep z.d z.old)) := by
  let s:=copy source
  let ports_:=s.first.second.second.second.second
  let e:=fun z:Tick=>commandEquiv (width z.d) (registers z.d)
  have rr:= (gather ports_.first command_tape).congr (fun z=>ports z Sum.inl)
  have ky:= (gather ports_.second.second.first command_tape).congr (fun z=>ports z (fun i=>.inr (.key i)))
  have vl:= (gather ports_.second.second.second command_tape).congr (fun z=>ports z (fun i=>.inr (.value i)))
  have live:Flag source (fun z=>z.out (.inr .live)):=by
    apply (at_bit command_tape ports_.second.first).congr
    intro z;simp [commandBits]
  have on:=lut (fun h l=>(!h)&&l) halted_ live
  have entry:Prints source (fun z=>cellFile z.newCell):=on.both (ky.both vl)
  have mem:=s.second.second.second.second.second.append (entry.both (constant source []))
  have regs_:=NativeDfsLeaf.MaskFile.choose halted_ s.second.first rr
  have finish:=regs_.both (s.second.second.first.both (s.second.second.second.first.both
    (s.second.second.second.second.first.both mem)))
  exact finish.congr (fun z=>(saved_formula z).symm)

end Tick
end Paper7.WordClass.Physical
#print axioms Paper7.WordClass.Physical.Tick.run
