import CanonicalRowsCP
import Paper7.CircuitLanguagePhysicalPreimage

namespace SharpUpper.Canonical.Physical.CPCursor
open Paper7.WordSimulation.MultiTape
open Paper7.ReductionLanguages
open Paper7.CircuitLanguages.Preparation
set_option maxHeartbeats 1000000

def rowDecider : Decider := ⟨2,2,rowTM,rowDriver.register.put .tag,0⟩

theorem row_done (word : Word) (pos : Nat) (out : Word) :
    rowDecider.stopped (rowConfig word pos .done out) :=
  Cursors.inactive rowDriver rowStop _ _ rfl

theorem step_blank (pre out : Word) (q : Mode) (live : q ≠ .done) :
    Paper7.WordSimulation.MultiTape.step rowTM (rowConfig pre pre.length q out) =
      rowConfig pre pre.length .done out := by
  have seen : (fun i : Fin 1 => tape pre i pre.length) = fun _ => none := by
    funext i
    simp [tape]
  have h : rowStop q (fun i : Fin 1 => tape pre i pre.length) = false := by
    cases q <;> simp_all [rowStop]
  unfold rowTM rowConfig
  rw [Cursors.active_one rowDriver rowStop _ _ h,seen]
  cases q <;> try contradiction
  all_goals simp [rowDriver,Cursors.advance,displacement]

theorem row_terminates (tail pre out : Word) (q : Mode) :
    ∃ t ≤ tail.length+1, ∃ pos z, z.length ≤ out.length+tail.length ∧
      Paper7.WordSimulation.MultiTape.run rowTM (rowConfig (pre++tail) pre.length q out) t =
        rowConfig (pre++tail) pos .done z := by
  induction tail generalizing pre out q with
  | nil =>
    by_cases h : q = .done
    · subst q
      exact ⟨0, by simp, pre.length,out,by simp,rfl⟩
    · refine ⟨1,by simp,pre.length,out,by simp,?_⟩
      simpa using step_blank pre out q h
  | cons b tail ih =>
    by_cases h : q = .done
    · subst q
      exact ⟨0, by simp, pre.length,out,by simp,rfl⟩
    · obtain ⟨t,ht,pos,z,hz,run⟩ := ih (pre++[b]) (out++rowEmit q b) (rowNext q b)
      have e : (pre ++ [b]) ++ tail = pre ++ b::tail := by simp
      have lp : (pre++[b]).length = pre.length+1 := by simp
      have le : (rowEmit q b).length ≤ 1 := by unfold rowEmit; split <;> decide
      refine ⟨1+t,by simp only [List.length_cons];omega,pos,z,?_,?_⟩
      · simp only [List.length_append] at hz
        simp only [List.length_cons]; omega
      · rw [Paper7.WordSimulation.MultiTape.RecordSource.Printer.run_add,
          show Paper7.WordSimulation.MultiTape.run rowTM (rowConfig (pre++b::tail) pre.length q out) 1 =
            Paper7.WordSimulation.MultiTape.step rowTM (rowConfig (pre++b::tail) pre.length q out) from rfl,
          step_rows _ _ _ _ _ h]
        rwa [e,lp] at run

#print axioms row_terminates

open Paper7.CircuitLanguages Paper7.CircuitLanguages.Relativized

theorem word_glyph_eq (word : Word) (j : Int) (b : Fin 2) :
    nativeGlyph (tape word 0 j) b = RawWriter.sourceCell (Fields.word word) j b := by
  by_cases neg : j < 0
  · simp [nativeGlyph,tape,RawWriter.sourceCell,neg]
  · by_cases inside : j.toNat < word.length
    · fin_cases b <;> simp [nativeGlyph,tape,RawWriter.sourceCell,Fields.word,neg,inside]
    · fin_cases b <;> simp [nativeGlyph,tape,RawWriter.sourceCell,Fields.word,neg,inside]

theorem row_initial (x : Input) : rowDecider.initial x =
    rowConfig (Fields.bits x) 0 .tag [] := by
  apply (Config.mk.injEq ..).mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · funext i j b
    change (rowDecider.initial x).tape i j b = _
    rw [source_cells]
    fin_cases i
    · change RawWriter.sourceCell x j b = nativeGlyph (tape (Fields.bits x) 0 j) b
      rw [word_glyph_eq,Fields.word_bits]
    · change false = nativeGlyph (Streaming.sym none [] j) b
      simp [Streaming.sym,nativeGlyph]

theorem row_output (word : Word) (pos : Nat) (q : Mode) (out : Word) (j : Int) (b : Fin 2) :
    (rowConfig word pos q out).tape 1 j b = RawWriter.sourceCell (Fields.word out) j b := by
  have h : Streaming.sym none (out.map some) j = tape out 0 j := by
    by_cases neg : j < 0
    · simp [Streaming.sym,tape,neg]
    · cases hh : out[j.toNat]? <;> simp [Streaming.sym,tape,neg,List.getElem?_map,hh]
  change nativeGlyph (Streaming.sym none (out.map some) j) b = _
  rw [h,word_glyph_eq]

def rowRewind := RewindWindow.machine (1 : Fin 2) blankBit
def rowWarm := pipe rowDecider rowRewind (RewindWindow.glyph .skip) 0

def rowOut : Fin rowWarm.k := ⟨1, by decide⟩

theorem row_warmed {x : Input} {t pos : Nat} {out : Word}
    (h : Paper7.WordSimulation.MultiTape.run rowTM (rowDecider.initial x) t =
      rowConfig (Fields.bits x) pos .done out) :
    ∃ u ≤ t+out.length+3, let C := (Paper7.WordSimulation.MultiTape.run rowWarm.machine (rowWarm.initial x) u)
      rowWarm.stopped C ∧ C.head rowOut=0 ∧
        ∀ j b, C.tape rowOut j b = RawWriter.sourceCell (Fields.word out) j b := by
  let P := rowConfig (Fields.bits x) pos .done out
  have endpos : P.head (1 : Fin 2) = out.length := by
    change ((out.map some).length : Int) = _
    simp
  have body (j : Nat) (hj : j<out.length) : blankBit (P.tape 1 (j:Int)) = false := by
    change (!(P.tape 1 (j:Int) 1)) = false
    rw [row_output]
    simp [RawWriter.sourceCell,Fields.word,hj]
  have left : blankBit (P.tape 1 (-1)) = true := by
    change (!(P.tape 1 (-1) 1)) = true
    rw [row_output]
    simp [RawWriter.sourceCell]
  obtain ⟨reset,stop⟩ := RewindWindow.open_recover P 1 blankBit out.length endpos body left
  have a : rowDecider.stopped (Paper7.WordSimulation.MultiTape.run rowTM (rowDecider.initial x) t) := by
    rw [h]; exact row_done _ _ _
  have b : rowRewind.table[code (read (Paper7.WordSimulation.MultiTape.run rowRewind
      (Sequential.transfer (RewindWindow.glyph .skip) (Paper7.WordSimulation.MultiTape.run
        rowTM (rowDecider.initial x) t)) (out.length+2)))]=none := by rw [h]; exact stop
  obtain ⟨u,limit,done,allDone⟩ := Sequential.stopped_composition rowTM rowRewind
    (RewindWindow.glyph .skip) (fun _ => false) (rowDecider.initial x) t (out.length+2) a b
  refine ⟨u,by omega,done,?_,?_⟩
  · change (Paper7.WordSimulation.MultiTape.run (Sequential.machine rowTM rowRewind
      (RewindWindow.glyph .skip))
      (Sequential.leftState (fun _ => false) (rowDecider.initial x)) u).head 1=0
    rw [allDone,h]
    change (Paper7.WordSimulation.MultiTape.run rowRewind
      (RewindWindow.openEntry P) (out.length+2)).head 1=0
    rw [rowRewind,reset]
    simp [RewindWindow.frame]
  · intro j b
    change (Paper7.WordSimulation.MultiTape.run (Sequential.machine rowTM rowRewind
      (RewindWindow.glyph .skip))
      (Sequential.leftState (fun _ => false) (rowDecider.initial x)) u).tape 1 j b = _
    rw [allDone,h]
    exact (congrArg (fun C => C.tape 1 j b) reset).trans (row_output (Fields.bits x) pos .done out j b)

#print axioms row_initial
#print axioms row_warmed

end SharpUpper.Canonical.Physical.CPCursor
