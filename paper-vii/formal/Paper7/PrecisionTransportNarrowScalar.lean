import Paper7.PrecisionTransportWorkingScalar

/-! Read the original low-width word directly out of a wider public
result. Dyadic factors used solely to represent a unit Taylor
coefficient do not enlarge the externally requested width. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.ScaleFile
open NativeBinary FinitePrecision TruncatedProbeMenu NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem low_word (m:ℤ→Bool) (a n A:ℕ) (x:TruncatedProbeMenu.Base) (v:view m a (A+n)=encode _ (TruncatedProbeMenu.reduce (A+n) x)):
    view m a n=encode n (TruncatedProbeMenu.reduce n x):=by
  let z:=TruncatedProbeMenu.reduce (A+n) x
  have raw:view m a (n+A)=BitStream.low (n+A) z.val []:=by
    exact (congrArg (fun i=>view m a i) (Nat.add_comm n A)).trans
      (v.trans (congrArg (fun i=>BitStream.low i z.val []) (Nat.add_comm A n)))
  rw [view_append,NativeBinaryGeometrySplit.low_split] at raw
  have lo:=congrArg (List.take n) raw;rw [List.take_left' (view_length ..),List.take_left' (by simp only [BitStream.low_length,List.length_nil,Nat.add_zero])] at lo
  rw [←PromisePrecision.reduce_narrow (Nat.le_add_left n A),EffectivePrecision.narrow_val,encode_cast];exact lo
theorem restricted:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
    ∀W A p:ℕ,∀x y:ℤ,∀value_:Base,y≠0→(2*x.natAbs<2^W ∧ 2*y.natAbs<2^W)→
      rationalMap value_=2^A*((x:ℚ)/(y:ℚ))→
      Fields.bits (f (file W A p x y))=encode (p+1) (TruncatedProbeMenu.reduce (p+1) value_):=by
  obtain ⟨D,o,f,C,e,clk,write⟩:=PermissionExposedSliceFile.ordinary family (by decide:3≤252) slot ((Term.var 2).plus (.constant 1))
  refine ⟨D,o,f,C,e,clk,?_⟩;intro W A p x y c nz fits eq_
  have got:=emitted_pair W A p x y c nz fits eq_
  exact (write ..).trans (low_word _ _ (p+1) A c got)
end Paper7.NativeRow.PublicFile.ScaleFile
#print axioms Paper7.NativeRow.PublicFile.ScaleFile.restricted
