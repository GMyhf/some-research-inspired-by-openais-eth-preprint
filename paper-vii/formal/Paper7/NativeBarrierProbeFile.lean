import Paper7.NativeBarrierSourceFile
import Paper7.NativeBarrierSwitchFile

namespace Paper7.NativeBarrierSource
open NativeBinary NativeBarrier NativeBarrierHost NativePackets WordSimulation.MultiTape CounterCode.Stmt.Emitter
open FinitePrecision PermissionJetRingRegisters PermissionCompanionPolynomial Polynomial
open CircuitLanguages ReductionLanguages
open scoped Polynomial
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem original_probe_file:
    ∃D:Decider,∃out:Fin D.k,∃compute:Input→Input,∃C d:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>C*(N+1)^d) ∧
      ∀(w ell n h k r c:ℕ) (γ:SourceSeats.Word (k+1) r) (copies:Ports h↪Fin c)
        (b:Ports h→Bool) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (t:Word (k+2)) (ζ:AlgebraWord f w ell),
        let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree ζ)
          (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) (switches b)
        let source:=RawFamily.binarySource (by decide:6≤252) ![w,ell,n,h,2^(k+1),t.val] xs
        let F:=packing γ copies b (NativeBarrier.table (AlgebraWord f w ell) h)
        rep f hm degree (NativeBinary.memory (Fields.bits (compute source))) (RawFamily.outputBase source+resultAt w ell n h)
          (deformation F.P (NativeNetwork.leftValue F) (NativeNetwork.rightValue F) (NativePackets.weights F.P t ζ)):=by
  obtain ⟨D,out,compute,C,d,printer,correct⟩:=ordinary
  refine ⟨D,out,compute,C,d,printer,?_⟩
  intro w ell n h k r c γ copies b f hm degree t ζ
  dsimp only
  have value:=correct w ell n h (k+1) (by omega) f hm degree t ζ (switches b) (switches_length b)
  dsimp only at value
  have same:(fun i:Fin h=>NativeBarrierFrontend.weights t ζ 0 h
      (NativeBinary.memory (NativeJetBinaryPower.sourceFile ell (array f hm degree ζ)
        (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) (switches b))) i.val)=
      NativeBarrier.probePairs γ copies b
        (NativePackets.weights (packing γ copies b (NativeBarrier.table (AlgebraWord f w ell) h)).P t ζ):=by
    funext i xy
    exact actual_weights γ copies b f hm degree t ζ i xy
  rw [same] at value
  have power:(2:AlgebraWord f w ell)^(h+1)=(CanonicalLift.a h:AlgebraWord f w ell):=by
    simp [CanonicalLift.a,CanonicalLift.q,pow_succ,mul_comm]
  rw [power,←NativeBarrier.every_probe γ copies b t ζ] at value
  exact value

end Paper7.NativeBarrierSource
#print axioms Paper7.NativeBarrierSource.original_probe_file
