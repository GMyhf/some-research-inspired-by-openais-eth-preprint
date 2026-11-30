import Paper7.PrecisionTransportReciprocalFrame
import Paper7.PrecisionTransportOriginalScalar
import Paper7.PrecisionTransportNarrowScalar

/-! An ordinary program on the reached parent, the legal mesh/Taylor
address, and the requested width computes the actual local reciprocal
at that width. Every signed integer operand comes from the original
graph; neither a jet coefficient nor a reciprocal table is on input. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.Original
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeValueOracle NativeBinary FinitePrecision
  WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints
theorem exponent_:Prints query (fun q=>tally q.1.1.s.a):=
  (copy query).first.second.then_ ((NodePoint.field 1).reindex (fun q:Query=>(q.1.1.q q.1.2).node))
theorem reciprocal:Prints clocked (fun z=>let i:=coord_ z.1;let H:=h z.1.1.1.s.E z.1.1.1.z.u
    encode (z.2+1) (TruncatedProbeMenu.reduce (z.2+1) (Reciprocal.scalar i.1 H i.2.val))):=by
  let s:=copy clocked;let t:=fun z:Query×ℕ=>z.1
  let i:=fun z:Query×ℕ=>coord_ z.1;let a:=fun q:Query=>q.1.1.s.a
  let u:=fun q:Query=>q.1.1.z.u;let M:=fun q:Query=>q.1.1.s.E
  let H:=fun z:Query×ℕ=>h (M z.1) (u z.1)
  let A:=fun z:Query×ℕ=>(a z.1+1)*(i z).2.val
  have ex:=s.first.then_ (exponent_.reindex t)
  have shift:Prints clocked (fun z=>tally (A z)):=NativePublicNumbers.mul clocked _ _ ex.successor s.first.second
  have ww:=s.first.then_ (sized.reindex t)
  let dims:=fun z:Query×ℕ=>ScaleFile.params (realWidth z.1) (A z) z.2
  have fields (k:Fin 3):Prints clocked (fun z=>tally (dims z k)):=by
    fin_cases k
    · exact ww
    · exact shift
    · exact s.second
  have integers:=Reciprocal.raw_pair query a u M coord_ scheduled_query
  have raw:=Files.frame clocked (by decide:3≤252) dims _ fields (s.first.then_ (integers.reindex t))
  obtain ⟨D,o,f,C,d,clk,run_⟩:=ScaleFile.restricted
  apply raw.raw clk;intro z
  exact run_ _ _ _ _ _ _ (Reciprocal.nz (i z).1 (H z)) (Reciprocal.heights (i z)) (Reciprocal.exact_pair (i z).1 (H z) (i z).2.val)
end Paper7.NativeRow.PublicFile.Original
#print axioms Paper7.NativeRow.PublicFile.Original.reciprocal
