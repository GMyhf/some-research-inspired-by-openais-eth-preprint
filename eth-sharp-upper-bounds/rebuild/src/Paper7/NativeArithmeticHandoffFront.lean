import Paper7.NativeArithmeticHandoffMarker
import Paper7.WordMultiTapeResumePlaced

namespace Paper7.NativeArithmeticFile.Handoff
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeBoolean

def scanner (F : Family 3):=MultiTape.Placement.machine (sourceLayout F) low7 Transpose.machine
def marker (F : Family 3):=Preset.machine (stamp F)
def firstMachine (F : Family 3):=Sequential.machine (marker F) (scanner F) scannerEntry
def firstStart (F : Family 3) (D : Description) (xs : List Bool):=Sequential.leftState scannerEntry (rawStart F D xs)

theorem equal_media {C : Config q sourceSize 7} {R : Config r sourceSize 7}
    (F : Family 3) (xs : List Bool) (marked : Bool) (b : Fin t→Bool) (heads : C.head=R.head) (cells : C.tape=R.tape) :
    Sequential.transfer b (sourceState F xs marked C)=Sequential.transfer b (sourceState F xs marked R):=by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
  · funext i
    change ((sourceLayout F).lookup i).elim 0 C.head=((sourceLayout F).lookup i).elim 0 R.head
    rw [heads]
  · funext i z h
    simp only [sourceState,MultiTape.Placement.fill,backdrop,cells]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem captured_run (F : Family 3) (D : Description) (xs : List Bool) : ∃t,t≤Transpose.clock.eval D.write.length+2 ∧
    let C:=MultiTape.run (firstMachine F) (firstStart F D xs) t
    Sequential.transfer (glyph .walk) C=captured F D xs ∧ (firstMachine F).table[code (read C)]=none:=by
  let L:=marker F
  let R:=scanner F
  let C:=rawStart F D xs
  let S:=Transpose.boot D.write
  have one : MultiTape.run L C 1=Preset.paint (stamp F) C:=Preset.one (stamp F) C rfl
  have endOne : L.table[code (read (MultiTape.run L C 1))]=none:=by rw [one];exact Preset.stopped .. 
  have entry_ : Sequential.transfer scannerEntry (MultiTape.run L C 1)=tagged F D xs:=by rw [one];exact stamp_entry ..
  obtain ⟨u,hu,heads,cells,halt⟩:=Transpose.full_halt D
  let out:=MultiTape.run Transpose.machine S u
  have ran : MultiTape.run R (tagged F D xs) u=sourceState F xs true out:=MultiTape.Placement.run_fill ..
  have visible : MultiTape.Placement.restrict (sourceLayout F) low7 (sourceState F xs true out)=out:=MultiTape.Placement.restrict_fill ..
  have endTwo : R.table[code (read (MultiTape.run R (Sequential.transfer scannerEntry (MultiTape.run L C 1)) u))]=none:=by
    rw [entry_,ran];apply (MultiTape.Placement.stopped_exact ..).mpr;rw [visible];exact halt
  obtain ⟨t,ht,stopped_,whole⟩:=Sequential.stopped_composition L R scannerEntry scannerEntry C 1 u endOne endTwo
  rw [entry_,ran] at whole
  refine ⟨t,by omega,?_,stopped_⟩
  have transit:=congrArg (Sequential.transfer (glyph .walk)) whole
  exact transit.trans (equal_media F xs true (glyph .walk) heads cells)

end Paper7.NativeArithmeticFile.Handoff
#print axioms Paper7.NativeArithmeticFile.Handoff.captured_run
