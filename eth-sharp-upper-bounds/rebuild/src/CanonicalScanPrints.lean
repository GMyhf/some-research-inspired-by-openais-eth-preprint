import CanonicalScan
namespace SharpUpper.Canonical.Physical.CPCursor
open Paper7.WordSimulation.MultiTape
open Paper7.ReductionLanguages
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Relativized Paper7.CircuitLanguages.Preparation
open Paper7.NativeDfsControl.Files
set_option maxHeartbeats 1000000

def Scan.decider (A : Scan) : Decider := ⟨2,2,A.tm,A.drv.register.put A.initial,0⟩

theorem Scan.done (A : Scan) (word : Word) (pos : Nat) (out : Word) :
    A.decider.stopped (A.cfg word pos .done out) :=
  Cursors.inactive A.drv rowStop _ _ rfl

theorem Scan.initial_cfg (A : Scan) (x : Input) : A.decider.initial x =
    A.cfg (Fields.bits x) 0 A.initial [] := by
  apply (Config.mk.injEq ..).mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · funext i j b
    change (A.decider.initial x).tape i j b = _
    rw [source_cells]
    fin_cases i
    · change RawWriter.sourceCell x j b = nativeGlyph (tape (Fields.bits x) 0 j) b
      rw [word_glyph_eq,Fields.word_bits]
    · change false = nativeGlyph (Streaming.sym none [] j) b
      simp [Streaming.sym,nativeGlyph]

theorem Scan.output (A : Scan) (word : Word) (pos : Nat) (q : Mode) (out : Word) (j : Int) (b : Fin 2) :
    (A.cfg word pos q out).tape 1 j b = RawWriter.sourceCell (Fields.word out) j b := by
  have h : Streaming.sym none (out.map some) j = tape out 0 j := by
    by_cases neg : j < 0
    · simp [Streaming.sym,tape,neg]
    · cases hh : out[j.toNat]? <;> simp [Streaming.sym,tape,neg,List.getElem?_map,hh]
  change nativeGlyph (Streaming.sym none (out.map some) j) b = _
  rw [h,word_glyph_eq]


def Scan.warm (A : Scan) := pipe A.decider rowRewind (RewindWindow.glyph .skip) 0

def Scan.out (A : Scan) : Fin A.warm.k := ⟨1, by change 1 < 2; decide⟩

theorem Scan.warmed (A : Scan) {x : Input} {t pos : Nat} {out : Word}
    (h : Paper7.WordSimulation.MultiTape.run A.tm (A.decider.initial x) t =
      A.cfg (Fields.bits x) pos .done out) :
    ∃ u ≤ t+out.length+3, let C := (Paper7.WordSimulation.MultiTape.run A.warm.machine (A.warm.initial x) u)
      A.warm.stopped C ∧ C.head A.out=0 ∧
        ∀ j b, C.tape A.out j b = RawWriter.sourceCell (Fields.word out) j b := by
  let P := A.cfg (Fields.bits x) pos .done out
  have endpos : P.head (1 : Fin 2) = out.length := by
    change ((out.map some).length : Int) = _
    simp
  have body (j : Nat) (hj : j<out.length) : blankBit (P.tape 1 (j:Int)) = false := by
    change (!(P.tape 1 (j:Int) 1)) = false
    rw [A.output]
    simp [RawWriter.sourceCell,Fields.word,hj]
  have left : blankBit (P.tape 1 (-1)) = true := by
    change (!(P.tape 1 (-1) 1)) = true
    rw [A.output]
    simp [RawWriter.sourceCell]
  obtain ⟨reset,stop⟩ := RewindWindow.open_recover P 1 blankBit out.length endpos body left
  have a : A.decider.stopped (Paper7.WordSimulation.MultiTape.run A.tm (A.decider.initial x) t) := by
    rw [h]; exact A.done _ _ _
  have b : rowRewind.table[code (read (Paper7.WordSimulation.MultiTape.run rowRewind
      (Sequential.transfer (RewindWindow.glyph .skip) (Paper7.WordSimulation.MultiTape.run
        A.tm (A.decider.initial x) t)) (out.length+2)))]=none := by rw [h]; exact stop
  obtain ⟨u,limit,done,allDone⟩ := Sequential.stopped_composition A.tm rowRewind
    (RewindWindow.glyph .skip) (fun _ => false) (A.decider.initial x) t (out.length+2) a b
  refine ⟨u,by omega,done,?_,?_⟩
  · change (Paper7.WordSimulation.MultiTape.run (Sequential.machine A.tm rowRewind
      (RewindWindow.glyph .skip))
      (Sequential.leftState (fun _ => false) (A.decider.initial x)) u).head 1=0
    rw [allDone,h]
    change (Paper7.WordSimulation.MultiTape.run rowRewind
      (RewindWindow.openEntry P) (out.length+2)).head 1=0
    rw [rowRewind,reset]
    simp [RewindWindow.frame]
  · intro j b
    change (Paper7.WordSimulation.MultiTape.run (Sequential.machine A.tm rowRewind
      (RewindWindow.glyph .skip))
      (Sequential.leftState (fun _ => false) (A.decider.initial x)) u).tape 1 j b = _
    rw [allDone,h]
    exact (congrArg (fun C => C.tape 1 j b) reset).trans (A.output (Fields.bits x) pos .done out j b)


/-- Generic normalization with the same bounded physical scan and rewind. -/
theorem Scan.prints (A : Scan) : Prints (fun w : Word => w) (A.result A.initial) := by
  refine ⟨A.warm,A.out,(fun x=>Fields.word (A.result A.initial (Fields.bits x))),4,1,?_,?_⟩
  · intro x
    obtain ⟨t,ht,p,hs,e⟩ := A.total (Fields.bits x) [] [] A.initial
    have h : Paper7.WordSimulation.MultiTape.run A.tm (A.decider.initial x) t =
      A.cfg (Fields.bits x) p .done (A.result A.initial (Fields.bits x)) := by
      rw [A.initial_cfg]; simpa using e
    obtain ⟨u,hu,done⟩ := A.warmed h
    refine ⟨u,?_,done⟩
    have hx : (Fields.bits x).length=x.1 := by cases x; simp [Fields.bits]
    simp only [hx] at ht hs
    simp only [pow_one]
    omega
  · intro w
    change Fields.word (A.result A.initial (Fields.bits (Fields.word w))) = _
    rw [Fields.bits_word]

#print axioms Scan.initial_cfg
#print axioms Scan.warmed
#print axioms Scan.prints
end SharpUpper.Canonical.Physical.CPCursor