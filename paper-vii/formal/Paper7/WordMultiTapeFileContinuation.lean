import Paper7.WordMultiTapeCompiledExecution

/-! The record compiler can start just past a file produced by an append
head. Its first actual subroutine walks to the left sentinel and returns
that head to zero without disturbing the input memory or other heads. -/
namespace Paper7.WordSimulation.MultiTape.RecordSource.Physical
open Guarded StreamCode

def rewindMachine := RewindWindow.machine (0:Fin 5) StreamCode.blank
def boot := (Physical.start [] (fun _=>false)).register
def continuation := Sequential.machine rewindMachine Physical.machine boot
def deposited (xs : List Fetch) (m : ℤ→Bool) : Config 2 5 7:=
  ⟨RewindWindow.glyph .skip,fun i=>if i=0 then (file xs).length else 0,(Physical.start xs m).tape⟩
def resume_ (xs : List Fetch) (m : ℤ→Bool) := Sequential.leftState boot (deposited xs m)

theorem initial_heads (xs : List Fetch) (m : ℤ→Bool) (i : Fin 5) : (Physical.start xs m).head i=0:=by fin_cases i <;> rfl

theorem recovered_start (xs : List Fetch) (m : ℤ→Bool) :
    Sequential.transfer boot (RewindWindow.frame (deposited xs m) 0 .done 0)=Physical.start xs m := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,rfl⟩
  funext i
  fin_cases i <;> rfl

theorem from_end (xs : List Fetch) (m : ℤ→Bool) (live : ∀x∈xs,x.instr≠.plain .halt) :
    ∃t,t≤(file xs).length+(xs.map price).sum+2*(ops xs).length+12 ∧
      let R:=run continuation (resume_ xs m) t
      let s:=Guarded.eval (ops xs) (Interpreter.fresh m)
      (∀z,R.tape 3 z 0=s.mem z) ∧ R.head 4=s.out ∧ (∀z,R.tape 4 z 0=s.stream z) ∧
        continuation.table[code (read R)]=none := by
  let C:=deposited xs m
  have head : C.head 0=(file xs).length:=rfl
  have data (z : ℤ) : C.tape 0 z=Printer.symbol (Streaming.sym empty (file xs) z):=rfl
  obtain ⟨rew,stop⟩:=rewind_source C 0 xs live head data
  have entry : RewindWindow.openEntry C=C:=rfl
  rw [entry] at rew
  simp only [entry] at stop
  change run rewindMachine C ((file xs).length+2)=_ at rew
  let mid:=run rewindMachine C ((file xs).length+2)
  have hand : Sequential.transfer boot mid=Physical.start xs m:=by dsimp only [mid];rw [rew];exact recovered_start xs m
  obtain ⟨v,hv,memory,end_,stream,finish⟩:=execute xs m live
  have rightStop : Physical.machine.table[code (read (run Physical.machine (Sequential.transfer boot mid) v))]=none:=by
    simp only [hand];exact finish
  obtain ⟨t,ht,stopped,path⟩:=Sequential.stopped_composition rewindMachine Physical.machine boot boot C ((file xs).length+2) v stop rightStop
  change run continuation (resume_ xs m) t=Sequential.rightState mid.register (run Physical.machine (Sequential.transfer boot mid) v) at path
  rw [hand] at path
  refine ⟨t,by omega,fun z=>(congrArg (fun c=>c.tape 3 z 0) path).trans (memory z),
    (congrArg (fun c=>c.head 4) path).trans end_,fun z=>(congrArg (fun c=>c.tape 4 z 0) path).trans (stream z),stopped⟩

end Paper7.WordSimulation.MultiTape.RecordSource.Physical
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.Physical.from_end
