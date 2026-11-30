import Paper7.NormalBarrierSparseWalshCITapePalette
import Paper7.NormalBarrierSparseWalshCITapeCoefficientBits
import Paper7.NativeDfsPolynomialFiles

/-! The actual ordinary Walsh machine exports every output digit as a
standard binary result file. A static wire permutation on its first
arithmetic bank puts the old value and occupied tracks together. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapeCoefficient
open QuadraticVerifier TraceSlices QuotientRecovery FastWalsh WalshTape
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open NativeDfsControl

def palette (i : Fin 5) : Equiv.Perm (Fin 4) :=
  if i=1 then (Equiv.swap 0 1).trans (Equiv.swap 0 2) else Equiv.refl _
def native := TapePalette.wire palette (Loader.joined Loader.fft)
def machine : Decider := ⟨_,_,TrackPairs.machine (b:=2) native,Loader.control Loader.fft,0⟩
def outputTape : Fin machine.k:=TrackPairs.index (1:Fin 5) (0:Fin 2)
def file (h : X k→Bool) := payload (k+1) ((cube k).map (coefficient (indicator h)))

theorem wiring (x : Digit) (j : Fin 2) :
    symbol.put x (palette 1 (TrackPairs.index (0:Fin 2) j))=binaryCell (dataBit x) j := by
  cases x with
  | none=>fin_cases j <;> rfl
  | some v=>obtain ⟨a,b⟩:=v;fin_cases j <;> rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem physical (h : X k→Bool) : ∃t≤Loader.budget k,
    FileCall.Returns machine outputTape (Loader.source h) (Fields.word (file h)) t (Loader.budget k) := by
  let old:=Loader.binary Loader.fft
  let src:=Loader.source h
  let C:=TrackPairs.raw (k:=5) (b:=2) (Loader.control Loader.fft) src
  let M:=Loader.joined Loader.fft
  obtain ⟨t,fee,s,oldRun,oldStop,bank,_⟩:=Loader.raw_transform h
  let R:=run M C t
  have oldEq : run old.machine (old.initial src) t=TrackPairs.media (b:=2) R := by
    have init : old.initial src=TrackPairs.media (b:=2) C := TrackPairs.initial (b:=2) M (Loader.control Loader.fft) 0 src
    rw [init];exact TrackPairs.run_exact (b:=2) M C t
  have registers : R=Sequential.rightState (Loader.ctrl 6) s :=
    TapePalette.media_injective (by decide : 0<2) (oldEq.symm.trans oldRun)
  have stop_ : Repeat.fetch M R=none := by
    apply (TrackPairs.stopped (b:=2) M R).1
    rw [←oldEq];exact oldStop
  have start : TapePalette.frame palette C=C := TapePalette.raw (k:=5) (b:=2) palette (Loader.control Loader.fft) src (by
    intro i zi;have zero:i=(0:Fin 5):=Fin.ext (by simpa only [Fin.val_zero] using zi);subst i;rfl)
  have boot : machine.initial src=TrackPairs.media (b:=2) (TapePalette.frame palette C) := by
    rw [start];exact TrackPairs.initial (b:=2) native (Loader.control Loader.fft) 0 src
  have actual : run machine.machine (machine.initial src) t=TrackPairs.media (b:=2) (TapePalette.frame palette R) := by
    rw [boot];change run (TrackPairs.machine (b:=2) native) _ t=_
    rw [TrackPairs.run_exact (b:=2)]
    exact congrArg (TrackPairs.media (b:=2)) (TapePalette.trace palette M C t)
  have stopped_ : machine.stopped (run machine.machine (machine.initial src) t) := by
    rw [actual]
    apply (TrackPairs.stopped (b:=2) native _).2
    exact (TapePalette.stop palette M R).2 stop_
  have home:s.head 1=0:=congrArg (fun V=>V.head 0) bank
  let zs:=(cube k).map (coefficient (indicator h))
  have tape (z:ℤ) (j:Fin 4) : s.tape 1 z j=symbol.put (sym none (IntegerFile.pack (k+1) zs) z) j :=
    congrArg (fun V=>V.tape 0 z j) bank
  refine ⟨t,fee,Files.space_mono (FileCall.from_clock machine outputTape src (Fields.word (file h)) t ⟨stopped_,?_,?_⟩) fee⟩
  · rw [actual,registers]
    simp only [outputTape,TrackPairs.media,TrackPairs.coordinates_index,TapePalette.frame,Sequential.rightState]
    exact home
  · intro z j;rw [actual,registers]
    simp only [outputTape,TrackPairs.media,TrackPairs.coordinates_index,TapePalette.frame,Sequential.rightState,tape]
    exact (wiring _ j).trans ((congrArg (fun s=>binaryCell s j) (read_bit (k+1) zs z)).trans (binary_cells (file h) z j))

end Paper7.NormalBarrier.SparseWalshCI.TapeCoefficient
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeCoefficient.physical

