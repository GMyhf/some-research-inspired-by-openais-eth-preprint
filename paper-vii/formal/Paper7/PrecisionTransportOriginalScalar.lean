import Paper7.PrecisionTransportActualBudget
import Paper7.PrecisionTransportWorkingScalar

/-! The original reached parent and the named point/order are the only
coefficient data on input. The same public machine determines A_v,
writes both true signed words, and returns the finite little-endian
scalar at the requested widened row precision. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.Original
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeBinary FinitePrecision
  WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints
def clocked (z:Query×ℕ):Files.Word:=Files.pair (query z.1) (tally z.2)
theorem sized:Prints query (fun q=>tally (realWidth q)):=by
  let w:=fun q:Query=>realWidth q
  have twice:Prints query (fun q=>tally (2*w q)):=row.length_.congr (by intro q;rw [List.length_append,encode_length,encode_length,two_mul])
  have half:=NativePublicNumbers.quotient_from query (fun q=>2*w q) (fun _=>2) (fun _=>by exact (by decide:0<2)) twice (constant _ (tally 2))
  exact half.congr (fun q=>congrArg tally (Nat.mul_div_cancel_left (w q) (by decide:0<2)))
def scaleData (z:Query×ℕ):Input:=
  ScaleFile.file (realWidth z.1) (budget z.1.1.1.s.a z.1.1.1.z.u z.1.1.1.s.E) z.2 (numerator_ z.1) (denominator_ z.1)
theorem scale_inputs:Prints clocked (fun z=>Fields.bits (scaleData z)):=by
  let s:=copy clocked
  let level:=fun z:Query×ℕ=>z.1.1.1
  let A:=fun z:Query×ℕ=>budget (level z).s.a (level z).z.u (level z).s.E
  let fields:=fun z:Query×ℕ=>ScaleFile.params (realWidth z.1) (A z) z.2
  have graph:Prints clocked (PublicSweep.raw∘level):=s.first.first.first.both s.first.first.second.first
  have guard_:=graph.then_ (guard.reindex level)
  have dims (j:Fin 3):Prints clocked (fun z=>tally (fields z j)):=by
    fin_cases j
    · exact s.first.then_ (sized.reindex Prod.fst)
    · exact guard_
    · exact s.second
  have signed_:=s.first.then_ (row.reindex Prod.fst)
  exact Files.frame clocked (by decide:3≤252) fields _ dims signed_
set_option maxHeartbeats 750000 in
theorem guarded_scalar:Prints clocked (fun z=>
    let i:=coord_ z.1;let A:=budget z.1.1.1.s.a z.1.1.1.z.u z.1.1.1.s.E
    encode (A+(z.2+1)) (TruncatedProbeMenu.reduce (A+(z.2+1)) (scaled i))):=by
  obtain ⟨D,o,f,C,e,clk,run_⟩:=ScaleFile.ordinary
  exact scale_inputs.raw clk (fun z=>run_ (coord_ z.1) z.2)
end Paper7.NativeRow.PublicFile.Original
#print axioms Paper7.NativeRow.PublicFile.Original.guarded_scalar
