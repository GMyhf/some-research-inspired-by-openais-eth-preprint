import Paper7.CircuitLanguageOrdinaryPrinter

/-! The printer leaves its output head at the first blank. A separately
compiled ordinary rewind visits the left blank and returns to cell zero
without disturbing the word or any other tape. -/
namespace Paper7.CircuitLanguages.Preparation
open Relativized Counter WordSimulation.MultiTape ReductionLanguages

def pipe (D : Decider) (R : WordSimulation.MultiTape.Machine q D.k 2) (rc : Fin q→Bool) (a : Fin q) : Decider :=
  ⟨_,D.k,Sequential.machine D.machine R rc,Sequential.registers false D.control (fun _ => false),Sequential.rightRef a⟩

theorem pipe_start (D : Decider) (R : WordSimulation.MultiTape.Machine q D.k 2) (rc : Fin q→Bool)
    (a : Fin q) (x : Input) : (pipe D R rc a).initial x=Sequential.leftState (fun _ => false) (D.initial x) := rfl

def blankBit (f : Fin 2→Bool) := !(f 1)
def rewind (r : ℕ) := RewindWindow.machine (port r) blankBit

def warm (a : Piece r) : Decider := pipe (binary (Counter.machine a.code)) (rewind r) (RewindWindow.glyph .skip) 0

theorem warmed {a : Piece r} {x : Input} {s : Data r} {L : ℕ}
    (path : Runs a x (fun _ => false) Data.empty s L) :
    ∃t≤L+s.word.length+4,let C := run (warm a).machine ((warm a).initial x) t
      (warm a).stopped C ∧ C.head (port r)=0 ∧
      ∀z b,C.tape (port r) z b=RawWriter.sourceCell (Fields.word s.word) z b := by
  let D := binary (Counter.machine a.code)
  obtain ⟨n,le,i,wrote,halt⟩ := printed path
  let P := physical x (s.atPC i)
  have wroteD : run D.machine (D.initial x) n=P := wrote
  have endpos : P.head (port r)=s.word.length := by simp [P,physical,Data.atPC,port]
  have body (j : ℕ) (within : j<s.word.length) : blankBit (P.tape (port r) (j:ℤ))=false := by
    change (!(outTape s.word.reverse (j:ℤ) 1))=false
    simpa only [Bool.not_eq_false'] using present s.word.reverse ⟨j,by simpa using within⟩
  have left : blankBit (P.tape (port r) (-1))=true := by
    change (!(outTape s.word.reverse (-1) 1))=true
    rw [left_blank _ _ (by decide)]
    rfl
  obtain ⟨reset,stopped⟩ := RewindWindow.open_recover P (port r) blankBit s.word.length endpos body left
  have first : D.machine.table[code (read (run D.machine (D.initial x) n))]=none := by
    rw [wroteD]
    exact halt
  have second : (rewind r).table[code (read (run (rewind r)
      (Sequential.transfer (RewindWindow.glyph .skip) (run D.machine (D.initial x) n)) (s.word.length+2)))]=none := by
    rw [wroteD]
    exact stopped
  obtain ⟨t,limit,done,allDone⟩ := Sequential.stopped_composition D.machine (rewind r) (RewindWindow.glyph .skip)
    (fun _ => false) (D.initial x) n (s.word.length+2) first second
  refine ⟨t,by omega,?_,?_,?_⟩
  · exact done
  · change (run (Sequential.machine D.machine (rewind r) (RewindWindow.glyph .skip)) (Sequential.leftState (fun _ => false) (D.initial x)) t).head (port r)=0
    rw [allDone,wroteD]
    change (run (rewind r) (RewindWindow.openEntry P) (s.word.length+2)).head (port r)=0
    rw [rewind,reset]
    simp [RewindWindow.frame]
  · intro z b
    change (run (Sequential.machine D.machine (rewind r) (RewindWindow.glyph .skip)) (Sequential.leftState (fun _ => false) (D.initial x)) t).tape (port r) z b=_
    rw [allDone,wroteD]
    exact (congrArg (fun C => C.tape (port r) z b) reset).trans (output_cells s.word z b)

end Paper7.CircuitLanguages.Preparation
#print axioms Paper7.CircuitLanguages.Preparation.warmed
