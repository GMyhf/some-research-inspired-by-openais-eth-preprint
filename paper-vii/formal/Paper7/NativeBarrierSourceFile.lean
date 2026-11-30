import Paper7.NativeBarrierSource
import Paper7.RawFamilyRAMViews

namespace Paper7.NativeBarrierSource
open NativeBinary NativePackets WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open CircuitLanguages ReductionLanguages
open scoped Polynomial
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

@[irreducible] def machineFamily:Family 6:=program (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
def resultAt (w ell n h:ℕ):ℕ:=(result (.var 0) (.var 1) (.var 2) (.var 3)).eval ![w,ell,n,h]

theorem ordinary:
    ∃D:Decider,∃out:Fin D.k,∃compute:Input→Input,∃C d:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>C*(N+1)^d) ∧
      ∀(w ell n h a:ℕ) (positive:0<a) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (t:Word (a+1)) (ζ:AlgebraWord f w ell) (bs:List Bool),bs.length=2*h→
        let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree ζ)
          (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) bs
        let source:=RawFamily.binarySource (by decide:6≤252) ![w,ell,n,h,2^a,t.val] xs
        rep f hm degree (NativeBinary.memory (Fields.bits (compute source))) (RawFamily.outputBase source+resultAt w ell n h)
          (NativeBarrierCarry.output (2^(h+1))
            (NativeBarrierCarry.run h (fun i=>NativeBarrierFrontend.weights t ζ 0 h (NativeBinary.memory xs) i.val))):=by
  obtain ⟨D,out,compute,C,d,printer,ram⟩:=RawFamily.array_files machineFamily (by decide)
  refine ⟨D,out,compute,C,d,printer,?_⟩
  intro w ell n h a positive f hm degree t ζ bs length_
  dsimp only
  let v:Fin 6→ℕ:=![w,ell,n,h,2^a,t.val]
  let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree ζ)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) bs
  have original:=computed (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) v
    f hm degree rfl positive t rfl rfl ζ bs length_
  have pv:(result (.var 0) (.var 1) (.var 2) (.var 3)).eval v=resultAt w ell n h:=rfl
  rw [pv] at original
  intro r i hr hi
  have data:=ram v xs (slot w (resultAt w ell n h) (n+1) r i) w
  rw [machineFamily] at data
  simpa only [slot,Nat.add_assoc] using data.trans (original r i hr hi)

end Paper7.NativeBarrierSource
#print axioms Paper7.NativeBarrierSource.ordinary
