import Paper7.NativeBarrierProbeFile
import Paper7.AlgebraPermissionExposedSliceFile
import Paper7.NativeJetArrayFile

namespace Paper7.NativeBarrierSource
open NativeBinary NativeBarrier NativeBarrierHost NativePackets WordSimulation.MultiTape CounterCode.Stmt.Emitter
open FinitePrecision PermissionJetRingRegisters PermissionCompanionPolynomial Polynomial PermissionCoordinateInput
open CircuitLanguages ReductionLanguages
open scoped Polynomial
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem compact_probe_file:
    ∃D:Decider,∃out:Fin D.k,∃compute:Input→Input,∃C d:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>C*(N+1)^d) ∧
      ∀(w ell n h k r c:ℕ) (γ:SourceSeats.Word (k+1) r) (copies:Ports h↪Fin c)
        (b:Ports h→Bool) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (t:Word (k+2)) (ζ:AlgebraWord f w ell),
        let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree ζ)
          (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) (switches b)
        let source:=RawFamily.binarySource (by decide:6≤252) ![w,ell,n,h,2^(k+1),t.val] xs
        let F:=packing γ copies b (NativeBarrier.table (AlgebraWord f w ell) h)
        Fields.bits (compute source)=xBlock w ell (n+1)
          (array f hm degree (deformation F.P (NativeNetwork.leftValue F) (NativeNetwork.rightValue F)
            (NativePackets.weights F.P t ζ))):=by
  let width:Term 6:=NativeJetStore.sizeT (.var 0) (.var 1) ((Term.var 2).plus (.constant 1))
  obtain ⟨D,out,compute,C,d,printer,correct⟩:=PermissionExposedSliceFile.ordinary machineFamily
    (by decide:6≤252) (result (.var 0) (.var 1) (.var 2) (.var 3)) width
  refine ⟨D,out,compute,C,d,printer,?_⟩
  intro w ell n h k r c γ copies b f hm degree t ζ
  dsimp only
  let v:Fin 6→ℕ:=![w,ell,n,h,2^(k+1),t.val]
  let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree ζ)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) (switches b)
  have value:=computed (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) v
    f hm degree rfl (by omega:k+1>0) t rfl rfl ζ (switches b) (switches_length b)
  dsimp only at value
  have same:(fun i:Fin h=>NativeBarrierFrontend.weights t ζ 0 h (NativeBinary.memory xs) i.val)=
      NativeBarrier.probePairs γ copies b
        (NativePackets.weights (packing γ copies b (NativeBarrier.table (AlgebraWord f w ell) h)).P t ζ):=by
    funext i xy
    exact actual_weights γ copies b f hm degree t ζ i xy
  change rep f hm degree _ _ (NativeBarrierCarry.output (2^(h+1))
    (NativeBarrierCarry.run h (fun i=>NativeBarrierFrontend.weights t ζ 0 h (NativeBinary.memory xs) i.val))) at value
  rw [same] at value
  have power:(2:AlgebraWord f w ell)^(h+1)=(CanonicalLift.a h:AlgebraWord f w ell):=by
    simp [CanonicalLift.a,CanonicalLift.q,pow_succ,mul_comm]
  rw [power,←NativeBarrier.every_probe γ copies b t ζ] at value
  have bytes:=NativeJetArrayFile.represented f hm degree _ _ _ value
  have out:=correct v xs
  rw [machineFamily] at out
  have size_:width.eval v=NativeJetStore.size w ell (n+1):=by
    simp only [width,NativeJetStore.sizeT,Term.times_value]
    rfl
  rw [size_] at out
  exact out.trans bytes

end Paper7.NativeBarrierSource
#print axioms Paper7.NativeBarrierSource.compact_probe_file
