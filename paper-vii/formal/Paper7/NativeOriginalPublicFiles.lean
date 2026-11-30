import Paper7.NativeOriginalCoordinateFile

/-! The physical public-kernel constructors return the original
creation-algebra coordinates, from that same original coordinate file. -/
namespace Paper7.NativeWordJet
open NativeBinary NativeCauchy FinitePrecision PermissionCompanionPolynomial
  PermissionJetProductCell CircuitLanguages NativeCauchyMachine Polynomial
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open scoped Polynomial

theorem original_probe_file:
    ∃D:ReductionLanguages.Decider,∃out:Fin D.k,∃compute:ReductionLanguages.Input→ReductionLanguages.Input,∃A c:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>A*(N+1)^c) ∧
      ∀(w ell n p:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (C T O:Word p) (z:NativeWords.Word (NativeOrder.Coeff f ell) w),
        let xs:=NativeJetBinaryPower.sourceFile ell (originalArray f hm degree z)
          (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) []
        let source:=RawFamily.binarySource (by decide : 7≤252) ![w,ell,n,2^p,C.val,T.val,O.val] xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q:Fin ell) (i:Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (resultBase w ell n) (n+1) q i) w=
            encode w (NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w
              ((finCongr degree).symm i,q) (probe _ C T O z)):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=NativeCauchyMachine.binary_file
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n p f hm degree C T O z
  dsimp only
  intro q i
  have answer:=values w ell n p f hm degree C T O (equiv (AdjoinRoot f) w ell z) q i
  rw [original_array,←map_probe,original_coordinate] at answer
  exact answer

theorem original_mode_file:
    ∃D:ReductionLanguages.Decider,∃out:Fin D.k,∃compute:ReductionLanguages.Input→ReductionLanguages.Input,∃A c:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>A*(N+1)^c) ∧
      ∀(w ell n p stride count:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (C T O:Word p) (_different:T≠O) (z:NativeWords.Word (NativeOrder.Coeff f ell) w),
        let xs:=NativeJetBinaryPower.sourceFile ell (originalArray f hm degree z)
          (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) []
        let source:=RawFamily.binarySource (by decide : 9≤252)
          ![w,ell,n,2^p,C.val,T.val,O.val,stride,count] xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q:Fin ell) (i:Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (resultBase w ell n) (n+1) q i) w=
            encode w (NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w
              ((finCongr degree).symm i,q) (mode C T O stride count z)):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=NativeCauchyMachine.mode_binary_file
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n p stride count f hm degree C T O different z
  dsimp only
  intro q i
  have answer:=values w ell n p stride count f hm degree C T O different (equiv (AdjoinRoot f) w ell z) q i
  rw [original_array,←map_mode,original_coordinate] at answer
  exact answer

#print axioms original_probe_file
#print axioms original_mode_file
end Paper7.NativeWordJet
