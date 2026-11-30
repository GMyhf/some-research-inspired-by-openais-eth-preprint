import Paper7.NormalBarrierSparseWalshCITapeRadixFinish

/-! A standard two-track binary file containing the runtime key width
and packed records is sorted by one uniform ordinary machine. The
returned standard file retains both delimiter and value bits, arbitrary
variable-length payloads and stable tie order. -/
namespace Paper7.NormalBarrier.SparseWalshCI.RadixInput
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming QuotientRecovery.WalshTape
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages NativeDfsControl

def palette (i:Fin 5):Equiv.Perm (Fin 4):=if i=3 then TapeCoefficient.palette 1 else Equiv.refl _
def native:=TapePalette.wire palette (joined proc)
def realMachine:Decider:=⟨_,_,TrackPairs.machine (b:=2) native,Loader.control proc,0⟩
def outTape:Fin realMachine.k:=TrackPairs.index (3:Fin 5) (0:Fin 2)
def costAll (k len:ℕ):=cost k len+1+sortedCost k len

theorem output_cell (xs:List Cell_) (z:ℤ) (j:Fin 2):
    symbol.put (sym none (Export.bytes xs) z) (palette 3 (TrackPairs.index (0:Fin 2) j))=
      RawWriter.sourceCell (Fields.word (packed xs)) z j := by
  have value:TapeCoefficient.dataBit (sym none (Export.bytes xs) z)=sym none ((packed xs).map some) z:=by
    by_cases h:z<0
    · simp [sym,TapeCoefficient.dataBit,h]
    · simp only [sym,if_neg h,Export.bytes,List.getElem?_map]
      cases (packed xs)[z.toNat]? <;>rfl
  exact (TapeCoefficient.wiring _ j).trans ((congrArg (fun s=>TapeCoefficient.binaryCell s j) value).trans (TapeCoefficient.binary_cells _ z j))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem packed_sort (k:ℕ) (xs:List TapeRadix.Record_) (uniform:∀r∈xs,r.1.length=k) :
    let src:=Fields.word (Loader.packet k (packed (TapeRadix.file xs)))
    let out:=Fields.word (packed (TapeRadix.file (TapeRadix.order xs k)))
    ∃u≤costAll k (TapeRadix.file xs).length,
      FileCall.Returns realMachine outTape src out u (costAll k (TapeRadix.file xs).length) := by
  let ys:=TapeRadix.file (TapeRadix.order xs k)
  let src:=Fields.word (Loader.packet k (packed (TapeRadix.file xs)))
  let old:=binary proc
  let M:=joined proc
  let C:=TrackPairs.raw (k:=5) (b:=2) (Loader.control proc) src
  obtain ⟨v,cv,dst,ran,stop,ht,tape⟩:=sorted_run k xs uniform
  obtain ⟨t,ct,s,oldRun,oldStop,proj⟩:=execute proc k (TapeRadix.file xs) v dst ran stop
  let R:=run M C t
  have oldEq:run old.machine (old.initial src) t=TrackPairs.media (b:=2) R:=by
    have init:old.initial src=TrackPairs.media (b:=2) C:=TrackPairs.initial (b:=2) M (Loader.control proc) 0 src
    rw [init];exact TrackPairs.run_exact (b:=2) M C t
  have registers:R=Sequential.rightState (Loader.ctrl 6) s:=TapePalette.media_injective (by decide:0<2) (oldEq.symm.trans oldRun)
  have stop_:Repeat.fetch M R=none:=by
    apply (TrackPairs.stopped (b:=2) M R).1;rw [←oldEq];exact oldStop
  have init:TapePalette.frame palette C=C:=TapePalette.raw (k:=5) (b:=2) palette (Loader.control proc) src (by
    intro i e;have z:i=0:=Fin.ext e;subst i;rfl)
  have boot:realMachine.initial src=TrackPairs.media (b:=2) (TapePalette.frame palette C):=by
    rw [init];exact TrackPairs.initial (b:=2) native (Loader.control proc) 0 src
  have actual:run realMachine.machine (realMachine.initial src) t=TrackPairs.media (b:=2) (TapePalette.frame palette R):=by
    rw [boot];change run (TrackPairs.machine (b:=2) native) _ t=_
    rw [TrackPairs.run_exact (b:=2)];exact congrArg (TrackPairs.media (b:=2)) (TapePalette.trace palette M C t)
  have terminal:realMachine.stopped (run realMachine.machine (realMachine.initial src) t):=by
    rw [actual];apply (TrackPairs.stopped (b:=2) native _).2;exact (TapePalette.stop palette M R).2 stop_
  have home:s.head 3=0:=(congrArg (fun V=>V.head 2) proj).trans ht
  have cells (z:ℤ) (j:Fin 4):s.tape 3 z j=symbol.put (sym none (Export.bytes ys) z) j:=(congrArg (fun V=>V.tape 2 z j) proj).trans (tape z j)
  have price:t≤costAll k (TapeRadix.file xs).length:=by dsimp only [costAll];omega
  refine ⟨t,price,NativeDfsControl.Files.space_mono (FileCall.from_clock realMachine outTape src _ t ⟨terminal,?_,?_⟩) price⟩
  · rw [actual,registers];simp only [outTape,TrackPairs.media,TrackPairs.coordinates_index,TapePalette.frame,Sequential.rightState];exact home
  · intro z j;rw [actual,registers];simp only [outTape,TrackPairs.media,TrackPairs.coordinates_index,TapePalette.frame,Sequential.rightState,cells]
    exact output_cell ys z j

end Paper7.NormalBarrier.SparseWalshCI.RadixInput
#print axioms Paper7.NormalBarrier.SparseWalshCI.RadixInput.packed_sort

