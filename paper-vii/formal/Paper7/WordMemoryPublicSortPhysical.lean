import Paper7.WordMemoryPublicSortSize
import Paper7.WordMultiTapeUnaryPrinterSource

/-! One fixed ordinary machine, with the genuine unary clock as its
only nonblank input, outputs the entire compact Batcher schedule,
returns its output head to zero, and halts in polynomially many steps. -/
namespace Paper7.WordSimulation.Bitonic.PublicTrace.File
open MultiTape MultiTape.CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation
set_option maxRecDepth 4096
def printer:Printer (Option Bool) 1:=output (some false) (some true) (.var 0)
def schedule (n : ℕ):=trace (sort (PackedLog.depth n)) 0
def description (n : ℕ):=encode (schedule n)
abbrev hardware:=BinaryOutput.machine printer
abbrev source (n : ℕ):=BinaryOutput.initial printer (fun _=>n)
abbrev inputPort:=BinaryOutput.inputPort printer
abbrev outputPort:=BinaryOutput.outputPort printer

theorem payload (n : ℕ):printer.text (fun _=>n)=(description n).map some:=by
  rw [printer,file_text];apply List.map_congr_left
  intro b _;cases b <;>rfl

theorem generated : ∃C e : ℕ,∀n : ℕ,let k:=PackedLog.depth n;let events_:=schedule n;let xs:=description n
    ((source n).register=(source 0).register ∧ (∀i,(source n).head i=0) ∧
      ∀i z j,(source n).tape i z j=if i=inputPort ∧ j=1 then UnaryLoader.bit n z else false) ∧
    (∃t,t≤C*(n+1)^e ∧ let R:=MultiTape.run hardware (source n) t
      hardware.table.get (code (read R))=none ∧ R.head outputPort=0 ∧
      ∀z j,R.tape outputPort z j=Relativized.RawWriter.sourceCell (Fields.word xs) z j) ∧
    parse xs=some (events_,[]) ∧ 4*comparisons events_=k*(k+1)*slots k ∧
    events_.length=(sort k).comparators+slots k-1 ∧
    xs.length≤2*BitStream.addressWidth (events_.length+1)+1+(4*(k+1)+3)*events_.length:=by
  obtain ⟨C,e,physical⟩:=BinaryOutput.uniform printer
  refine ⟨C,e,?_⟩;intro n
  refine ⟨⟨BinaryOutput.fixed_initial printer n,BinaryOutput.zero_heads printer _,BinaryOutput.bare printer n⟩,
    physical (fun _=>n) n (fun _=>le_rfl) _ (payload n),?_,?_,events _ 0,file_bound _⟩
  · simpa only [List.append_nil] using parses (schedule n) []
  · change 4*comparisons (trace _ _)=_
    rw [counts];exact sort_comparators _

theorem decoded_order [LinearOrder α] (n : ℕ) (inputs mem : ℕ→α)
    (source_:∀i<slots (PackedLog.depth n),mem i=inputs i):
    (∀i<slots (PackedLog.depth n),execute (schedule n) mem i=(sort (PackedLog.depth n)).run inputs i) ∧
    ∀i,slots (PackedLog.depth n)≤ i→execute (schedule n) mem i=mem i:=by
  have h:=interpreted (sort (PackedLog.depth n)) 0 inputs mem (by simpa only [Nat.zero_add] using source_)
  simpa [schedule] using h

end Paper7.WordSimulation.Bitonic.PublicTrace.File
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.File.generated
