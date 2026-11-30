import Paper7.NativeDfsOriginRowFile

/-! Normalize the two signed-word lengths before instantiating the
actual mesh. Both stored words include their own sign position. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.RowFile
open NativeBinary FinitePrecision PermissionCoordinateInput WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem normalized:∃M:Decider,∃o:Fin M.k,∃f:Input→Input,∃K e:ℕ,PrintsWithin M o f (fun l=>K*(l+1)^e) ∧
    ∀B p n C W V,∀A D:ℤ,∀(x:ℕ→Word n) (y:ℕ→Word (B+p)),
      0<p→n≤B+p→D≠0→D.natAbs≤2^B→0<W→0<V→A.natAbs<2^(W-1)→D.natAbs<2^(V-1)→
    Fields.bits (f (RawFamily.binarySource (by decide:6≤252) (params B p n C (W-1) (V-1))
      ((encode W (A:Word W)++encode V (D:Word V))++(words n C x++words (B+p) C y))))=
      words (B+p) C (fun i=>multiplier B p A D*((x i).val:Word (B+p))+y i):=by
  obtain ⟨M,o,f,K,e,time,run_⟩:=ordinary
  refine ⟨M,o,f,K,e,time,?_⟩
  intro B p n C W V A D x y pos width nz height wp vp as_ ds_
  cases W with
  | zero=>omega
  | succ w=>
    cases V with
    | zero=>omega
    | succ v=>
      have done_:=run_ B p n C w v A D x y pos width nz height as_ ds_
      simpa only [payload,List.append_assoc] using done_

end Paper7.NativeDfsOrigin.RowFile
#print axioms Paper7.NativeDfsOrigin.RowFile.normalized
