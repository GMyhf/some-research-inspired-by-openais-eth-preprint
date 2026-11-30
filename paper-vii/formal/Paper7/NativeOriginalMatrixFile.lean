import Paper7.NativeOriginalMatrixProgram
import Paper7.NativeOriginalCoordinateFile

/-! An original matrix coefficient is produced from the actual row
and column bit fields and the original creation-ring coordinates.
The signed-difference endpoint, coefficients and inverse are internal. -/
namespace Paper7.NativeOriginalMatrix
open NativeBinary NativeCauchy NativePackets NativeCauchyMachine NativeWordJet
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial
  CircuitLanguages NativeFinite MainReconstruction Polynomial
open scoped Polynomial

theorem binary_file:
    ∃D:ReductionLanguages.Decider,∃out:Fin D.k,∃compute:ReductionLanguages.Input→ReductionLanguages.Input,∃A c:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>A*(N+1)^c) ∧
      ∀(w ell n a B:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (G:Layout a B) (t:Word (a+1)) (p:Fin B) (i:Fin (G.rows p)) (j:Fin (G.cols p))
        (z:NativeWords.Word (NativeOrder.Coeff f ell) w),
        let xs:=NativeJetBinaryPower.sourceFile ell (originalArray f hm degree z)
          (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) (fields a (G.rowSlot p i).val (G.colSlot p j).val)
        let source:=RawFamily.binarySource (by decide : 6≤252) ![w,ell,n,a,2^a,t.val] xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q:Fin ell) (h:Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (shiftedResult w ell n (2*(a+1))) (n+1) q h) w=
            encode w (NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w
              ((finCongr degree).symm h,q) (weights G t z p i j)):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=RawFamily.array_files family (by decide)
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n a B f hm degree G t p i j z
  dsimp only
  intro q h
  let xs:=NativeJetBinaryPower.sourceFile ell (originalArray f hm degree z)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) (fields a (G.rowSlot p i).val (G.colSlot p j).val)
  have file_:=values ![w,ell,n,a,2^a,t.val] xs (slot w (shiftedResult w ell n (2*(a+1))) (n+1) q h) w
  have original:=source_output f hm degree G t p i j (equiv (AdjoinRoot f) w ell z)
  dsimp only at original
  rw [original_array] at original
  have result_:=(original q h q.isLt h.isLt).trans
    (congrArg (encode w) (component f hm degree _ q h))
  change _=encode w (coord (basis f hm degree) w
    (readJet ell q (probe _ (origin a) t (address G i j) (equiv (AdjoinRoot f) w ell z))) h) at result_
  rw [←map_probe,original_coordinate] at result_
  exact file_.trans result_

#print axioms binary_file
end Paper7.NativeOriginalMatrix
