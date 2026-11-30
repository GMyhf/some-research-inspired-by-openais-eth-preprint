import Paper7.WordMultiTapeStreamStart
import Paper7.WordMultiTapeGuardedFinish
import Paper7.WordMultiTapePlacedState

/-! A single five-tape machine physically compiles and executes address
records. Its opcode output is rewound in place and becomes the program
tape of the evaluator. Both work tapes are blank at the original entry. -/
namespace Paper7.WordSimulation.MultiTape.RecordSource.Physical
open Guarded StreamCode

def front : Placement.Layout 3 5:=.prefix (by decide)
def allTracks : Placement.Layout 7 7:=.refl 7
def rear : Placement.Layout 3 5 where
  slot:=![2,3,4]
  lookup:=![none,none,some 0,some 1,some 2]
  lookup_slot:=by intro i;fin_cases i <;> rfl
  slot_lookup:=by intro j i h;fin_cases j <;> fin_cases i <;> first | rfl | cases h

def low : Placement.Layout 5 7:=.prefix (by decide)
def background (q : ℕ) (m : ℤ→Bool) : Config q 5 7:=
  ⟨fun _=>false,fun _=>0,fun i z j=>if i=3 ∧ j=0 then m z else false⟩
def first:=Placement.machine front allTracks rewound
def second:=Placement.machine rear low Guarded.machine
def dispatch : Fin 3→Bool:=fun _=>false
def machine:=Sequential.machine first second dispatch
def start (xs : List Fetch) (m : ℤ→Bool):=Sequential.leftState dispatch (Placement.fill front allTracks (background _ m) (StreamCode.initial xs))

theorem handoff (m : ℤ→Bool) (R : Config ((1+2+1)+2+1) 3 7) (xs : List Fetch)
    (reset : R.head 2=0) (wrote : ∀z,R.tape 2 z=opGlyph (Guarded.tape (ops xs) z)) :
    Placement.restrict rear low (Sequential.transfer dispatch (Placement.fill front allTracks (background _ m) R))=
      Guarded.config (Guarded.tape (ops xs)) (Interpreter.fresh m) := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨funext (fun i=>by fin_cases i <;> rfl),?_,?_⟩
  · funext i;fin_cases i
    · exact reset
    · rfl
    · rfl
  · funext i z j;fin_cases i
    · change R.tape 2 z ⟨j.val,j.isLt.trans (by decide)⟩=glyph (Guarded.tape (ops xs) z) j
      rw [wrote]
      exact Printer.lower_track .. 
    · change (if (3:Fin 5)=3 ∧ low.slot j=0 then m z else false)=Interpreter.symbol (m z) j
      fin_cases j <;> rfl
    · fin_cases j <;> rfl

theorem observed (R : Config 3 5 7) (f : ℤ→Cmd) (s : Interpreter.State)
    (h : Placement.restrict rear low R=Guarded.config f (Guarded.done s)) :
    (∀z,R.tape 3 z 0=s.mem z) ∧ R.head 4=s.out ∧ (∀z,R.tape 4 z 0=s.stream z) := by
  refine ⟨fun z=>congrArg (fun c=>c.tape 1 z 0) h,congrArg (fun c=>c.head 2) h,fun z=>congrArg (fun c=>c.tape 2 z 0) h⟩

theorem execute (xs : List Fetch) (m : ℤ→Bool) (live : ∀x∈xs,x.instr≠.plain .halt) :
    ∃t,t≤(xs.map price).sum+2*(ops xs).length+9 ∧
      let R:=run machine (Physical.start xs m) t
      let s:=Guarded.eval (ops xs) (Interpreter.fresh m)
      (∀z,R.tape 3 z 0=s.mem z) ∧ R.head 4=s.out ∧ (∀z,R.tape 4 z 0=s.stream z) ∧
        machine.table[code (read R)]=none := by
  obtain ⟨u,hu,reset,image,halt⟩:=from_records xs live
  let small:=run rewound (StreamCode.initial xs) u
  let init:=Placement.fill front allTracks (background _ m) (StreamCode.initial xs)
  let mid:=Placement.fill front allTracks (background _ m) small
  have A : run first init u=mid:=Placement.run_fill ..
  have hold : first.table[code (read (run first init u))]=none:=by
    rw [A]
    apply (Placement.stopped_exact front allTracks rewound mid).2
    rw [show Placement.restrict front allTracks mid=small from Placement.restrict_fill ..]
    exact halt
  let D:=Sequential.transfer dispatch mid
  have hand : Placement.restrict rear low D=Guarded.config (Guarded.tape (ops xs)) (Interpreter.fresh m):=handoff m small xs reset image
  let s:=Guarded.eval (ops xs) (Interpreter.fresh m)
  let result:=run second D ((ops xs).length+1)
  have pc:=Guarded.finite (ops xs) m (op_live xs live)
  have projection : Placement.restrict rear low result=Guarded.config (Guarded.tape (ops xs)) (Guarded.done s):=by
    exact ((Placement.run_exact rear low Guarded.machine D _).trans (congrArg (fun C=>run Guarded.machine C _) hand)).trans pc.1
  have stop_ : second.table[code (read (run second (Sequential.transfer dispatch (run first init u)) ((ops xs).length+1)))]=none:=by
    rw [A]
    apply (Placement.stopped_exact rear low Guarded.machine result).2
    simp only [projection];exact pc.2
  obtain ⟨t,ht,stopped,both⟩:=Sequential.stopped_composition first second dispatch dispatch init u ((ops xs).length+1) hold stop_
  rw [A] at both
  change run machine (Physical.start xs m) t=Sequential.rightState mid.register result at both
  obtain ⟨memory,head,stream⟩:=observed result _ s projection
  dsimp only
  refine ⟨t,by omega,fun z=>(congrArg (fun c=>c.tape 3 z 0) both).trans (memory z),(congrArg (fun c=>c.head 4) both).trans head,
    fun z=>(congrArg (fun c=>c.tape 4 z 0) both).trans (stream z),stopped⟩

end Paper7.WordSimulation.MultiTape.RecordSource.Physical
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.Physical.execute
