import Paper7.NativeJetIntegerPrint
import Paper7.NativeBinaryIntegerCodec

/-! One fixed ordinary transducer converts any full signed binary
integer to every original coordinate in a growing quotient/jet ring.
The input retains its actual bit length even when the integer greatly
exceeds the requested working precision. -/
namespace Paper7.NativeJetInteger
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
  CircuitLanguages ReductionLanguages NativeFinite MainReconstruction PermissionCoordinateJet
open scoped Polynomial

theorem files:
    ∃D : Decider,∃out : Fin D.k,∃compute : Input→Input,∃A c : ℕ,
      Preparation.PrintsWithin D out compute (fun n=>A*(n+1)^c) ∧
      ∀(w ell n : ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (negative : Bool) (bs : List Bool),
        let source:=RawFamily.binarySource (by decide : 4≤252) ![w,ell,n,bs.length] (negative::bs)
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q : Fin ell) (i : Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (outputBase w ell (n+1) bs.length) (n+1) q i) w=
            encode w (coord (basis f hm degree) w (readJet ell q (integer negative bs:AlgebraWord f w ell)) i):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=RawFamily.array_files machineFamily (by decide)
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n f hm degree negative bs
  dsimp only
  intro q i
  have file_:=values ![w,ell,n,bs.length] (negative::bs)
    (slot w (outputBase w ell (n+1) bs.length) (n+1) q i) w
  rw [printed] at file_
  exact file_.trans (((output f hm degree w ell negative bs) q i q.isLt i.isLt).trans
    (congrArg (encode w) (component f hm degree _ q i)))

theorem canonical_file:
    ∃D : Decider,∃out : Fin D.k,∃compute : Input→Input,∃A c : ℕ,
      Preparation.PrintsWithin D out compute (fun n=>A*(n+1)^c) ∧
      ∀(w ell n : ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1) (z : ℤ),
        let source:=RawFamily.binarySource (by decide : 4≤252) ![w,ell,n,z.natAbs.size]
          (sign z::NativeJetBinaryPower.binary z.natAbs)
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q : Fin ell) (i : Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (outputBase w ell (n+1) z.natAbs.size) (n+1) q i) w=
            encode w (coord (basis f hm degree) w (readJet ell q (z:AlgebraWord f w ell)) i):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=files
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n f hm degree z
  have result_:=values w ell n f hm degree (sign z) (NativeJetBinaryPower.binary z.natAbs)
  simpa only [NativeJetBinaryPower.binary_length,canonical] using result_

#print axioms files
#print axioms canonical_file
end Paper7.NativeJetInteger
