import Paper7.NativeArithmeticHandoffFront
import Paper7.NativeArithmeticHandoffTarget
import Paper7.WordMultiTapeMeasuredJoin

/-! The physically transcribed matrix and the separately supplied
original input feed the fixed family machine. Both handoff controls
preserve all tapes and heads at their actual positions. -/
namespace Paper7.NativeArithmeticFile.Handoff
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeBoolean

def adapter (F : Family 3):=MultiTape.Placement.machine (adapterLayout F) all9 machine
def prefixMachine (F : Family 3):=Sequential.machine (firstMachine F) (adapter F) (glyph .walk)
def prefixStart (F : Family 3) (D : Description) (xs : List Bool):=Sequential.leftState (glyph .walk) (firstStart F D xs)
def solver (F : Family 3):=MultiTape.Placement.machine (targetLayout F) low8 F.machine
def fullMachine (F : Family 3):=Sequential.machine (prefixMachine F) (solver F) (entry F)
def start (F : Family 3) (D : Description) (xs : List Bool):=Sequential.leftState (entry F) (prefixStart F D xs)
def dataLane (F : Family 3):=(targetLayout F).slot (dataSlot F)
def inputMemory (D : Description) (xs : List Bool):=Streaming.sym false (Transpose.served D++xs)
def time (D : Description) (xs : List Bool):=Transpose.clock.eval D.write.length+cost (values D) (Transpose.served D) xs+3

set_option maxRecDepth 4096 in
theorem assembled_ready (F : Family 3) (D : Description) (xs : List Bool) (len : D.inputs=xs.length) :
    ∃t,t≤time D xs ∧ let R:=MultiTape.run (prefixMachine F) (prefixStart F D xs) t
      MultiTape.Placement.restrict (targetLayout F) low8 (Sequential.transfer (entry F) R)=F.boot (values D) (inputMemory D xs) ∧
      (prefixMachine F).table[code (read R)]=none:=by
  let k:=cost (values D) (Transpose.served D) xs
  let A:=firstMachine F
  let B:=adapter F
  let C:=firstStart F D xs
  obtain ⟨u,hu,at_,firstStop⟩:=captured_run F D xs
  obtain ⟨comp,_⟩:=handoff (values D) (Transpose.served D) xs len
  have run_ : MultiTape.run B (captured F D xs) k=adapted F D xs:=
    MultiTape.Placement.resume (adapterLayout F) all9 machine (captured F D xs) (captured_ready F D xs) comp
  have localStop := stopped (values D) (Transpose.served D) xs
  have visible : MultiTape.Placement.restrict (adapterLayout F) all9 (adapted F D xs)=rewinding (values D) (Transpose.served D) xs 0:=MultiTape.Placement.restrict_fill ..
  have afterStop:= (MultiTape.Placement.stopped_exact (adapterLayout F) all9 machine (adapted F D xs)).mpr (by rw [visible];exact localStop)
  obtain ⟨t,ht,finalStop,whole⟩:=Sequential.joined A B (glyph .walk) (glyph .walk) C u k (captured F D xs) (adapted F D xs) firstStop at_ run_ afterStop
  refine ⟨t,by change t≤Transpose.clock.eval D.write.length+k+3;omega,?_,finalStop⟩
  have projected:=congrArg (fun R=>MultiTape.Placement.restrict (targetLayout F) low8 (Sequential.transfer (entry F) R)) whole
  exact projected.trans (target_boot F D xs)

set_option maxRecDepth 4096 in
theorem execute (F : Family 3) (D : Description) (xs : List Bool) (len : D.inputs=xs.length) (u : ℕ)
    (halt : F.machine.table[code (read (MultiTape.run F.machine (F.boot (values D) (inputMemory D xs)) u))]=none) :
    ∃t,t≤time D xs+1+u ∧ let R:=MultiTape.run (fullMachine F) (start F D xs) t
      (∀i z j,R.tape ((targetLayout F).slot i) z (low8.slot j)=(MultiTape.run F.machine (F.boot (values D) (inputMemory D xs)) u).tape i z j) ∧
      (fullMachine F).table[code (read R)]=none:=by
  let A:=prefixMachine F
  let B:=solver F
  let C:=prefixStart F D xs
  obtain ⟨v,hv,view,readyStop⟩:=assembled_ready F D xs len
  let mid:=Sequential.transfer (entry F) (MultiTape.run A C v)
  let M:=MultiTape.run F.machine (F.boot (values D) (inputMemory D xs)) u
  have simulated : MultiTape.Placement.restrict (targetLayout F) low8 (MultiTape.run B mid u)=M:=
    (MultiTape.Placement.run_exact (targetLayout F) low8 F.machine mid u).trans (congrArg (fun P=>MultiTape.run F.machine P u) view)
  have stop_:= (MultiTape.Placement.stopped_exact (targetLayout F) low8 F.machine (MultiTape.run B mid u)).mpr (by rw [simulated];exact halt)
  obtain ⟨t,ht,stop,done_⟩:=Sequential.joined A B (entry F) (entry F) C v u mid (MultiTape.run B mid u) readyStop rfl rfl stop_
  refine ⟨t,by omega,?_,stop⟩;intro i z j
  have actual:=congrArg (fun Z=>Config.tape Z ((targetLayout F).slot i) z (low8.slot j)) done_
  exact actual.trans (congrArg (fun U=>Config.tape U i z j) simulated)

end Paper7.NativeArithmeticFile.Handoff
#print axioms Paper7.NativeArithmeticFile.Handoff.execute
