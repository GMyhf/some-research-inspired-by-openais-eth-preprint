import Paper7.NativeJetBinaryOutput
import Paper7.NativeBinaryIntegerCodec

/-! The powering endpoint uses the standard binary representation of
an arbitrary natural exponent and charges its true bit size. -/
namespace Paper7.NativeJetBinaryPower
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
  CircuitLanguages ReductionLanguages NativeFinite MainReconstruction PermissionCoordinateJet
open scoped Polynomial

theorem canonical_file:
    ∃D : Decider,∃out : Fin D.k,∃compute : Input→Input,∃A c : ℕ,
      Preparation.PrintsWithin D out compute (fun n=>A*(n+1)^c) ∧
      ∀(w ell n : ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (x:AlgebraWord f w ell) (N : ℕ),
        let xs:=sourceFile ell (array f hm degree x) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) (binary N)
        let source:=RawFamily.binarySource (by decide : 4≤252) ![w,ell,n,N.size] xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q : Fin ell) (i : Fin (n+1)),
          view data (RawFamily.outputBase source+
            slot w (pos w ell (n+1) (unitBase w ell (n+1) N.size) N.size) (n+1) q i) w=
              encode w (coord (basis f hm degree) w (readJet ell q (x^N)) i):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=binary_file
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n f hm degree x N
  simpa only [binary_length,binary_value] using values w ell n f hm degree x (binary N)

#print axioms canonical_file
end Paper7.NativeJetBinaryPower
