import Paper7.CircuitLanguagePreparedTape
import Paper7.CircuitOracleCountCopy

/-! The complete post-preparation head and tapes, including the
unchanged original source, are available for subsequent computation.
Rewinding the output changes only the physical output head. -/
namespace Paper7.CircuitLanguages.Preparation
open Relativized Counter WordSimulation.MultiTape ReductionLanguages

theorem warmed_media {a : Piece r} {x : Input} {s : Data r} {L : ℕ}
    (path : Runs a x (fun _=>false) Data.empty s L) :
    ∃t≤L+s.word.length+4,∃i : Fin a.phases,let C:=run (warm a).machine ((warm a).initial x) t
      (warm a).stopped C ∧ C.head=(fun j=>if j=port r then 0 else (physical x (s.atPC i)).head j) ∧
       C.tape=(physical x (s.atPC i)).tape := by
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
  refine ⟨t,by omega,i,done,?_,?_⟩
  · change (run (Sequential.machine D.machine (rewind r) (RewindWindow.glyph .skip))
      (Sequential.leftState (fun _=>false) (D.initial x)) t).head=_
    rw [allDone,wroteD]
    exact congrArg Config.head reset
  · change (run (Sequential.machine D.machine (rewind r) (RewindWindow.glyph .skip))
      (Sequential.leftState (fun _=>false) (D.initial x)) t).tape=_
    rw [allDone,wroteD]
    exact congrArg Config.tape reset

def duplicateCode := CountBank.transfer some
def duplicate := warm duplicateCode
def copyPort : Fin duplicate.k := port 13
def originalPort : Fin duplicate.k := (0 : Fin (TapeCount 13))

theorem duplicated (x : Input) : ∃t≤3*x.1+5,let C:=run duplicate.machine (duplicate.initial x) t
    duplicate.stopped C ∧ C.head copyPort=0 ∧ C.tape copyPort=RawWriter.sourceCell x ∧
    C.head originalPort=0 ∧ C.tape originalPort=RawWriter.sourceCell x := by
  have h := CountBank.copy_run x (fun _=>false) (fun _=>0) [] rfl some
  have path : Runs duplicateCode x (fun _=>false) Data.empty ⟨0,fun _=>0,Fields.bits x⟩ (2*x.1+1) := by
    simpa only [List.filterMap_some,List.nil_append] using h
  obtain ⟨t,le,i,done,head,tape⟩ := warmed_media path
  change t≤2*x.1+1+(Fields.bits x).length+4 at le
  simp only [Fields.bits,List.length_ofFn] at le
  unfold duplicate
  refine ⟨t,by omega,done,?_,?_,?_,?_⟩
  · rw [head];simp [copyPort]
  · rw [tape];funext z b
    change outTape (Fields.bits x).reverse z b=_
    simpa only [Fields.word_bits] using output_cells (Fields.bits x) z b
  · rw [head];rfl
  · rw [tape];rfl

end Paper7.CircuitLanguages.Preparation
#print axioms Paper7.CircuitLanguages.Preparation.duplicated
