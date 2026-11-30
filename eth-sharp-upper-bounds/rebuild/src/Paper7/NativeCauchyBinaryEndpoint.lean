import Paper7.NativeCauchyShiftedSource
import Paper7.NativeFieldChoiceFile

/-! The omitted endpoint is read from its actual binary field. A
single fixed ordinary source computes the original whole Cauchy probe,
including its own monic table, normalization data and full output array. -/
namespace Paper7.NativeCauchyMachine
open NativeBinary NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial
  CircuitLanguages NativeFinite MainReconstruction Polynomial
open scoped Polynomial

@[irreducible] def endpointBody:Family 8:=
  shiftedT (.var 0) (.var 1) (.var 2) ((Term.var 3).plus (.constant 1))
    (.var 4) (.var 5) (.var 6) (.var 7)
def endpointLive:Term 7:=
  (shiftedResultT (.var 0) (.var 1) (.var 2) ((Term.var 3).plus (.constant 1))).plus
    (NativeJetStore.sizeT (.var 0) (.var 1) ((Term.var 2).plus (.constant 1)))
@[irreducible] def endpointFamily:Family 7:=
  NativeFieldChoice.code endpointBody (.var 3) (.var 4) (.constant 0) endpointLive

theorem binary_endpoint_source (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell s:ℕ} (C T O:Word (s+1)) (z:AlgebraWord f w ell):
    let bs:=(BitStream.low (s+1) O.val []).reverse
    let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree z)
      (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) bs
    rep f hm degree (rows 0 (NativeBinary.memory xs)
      (endpointFamily.rows ![w,ell,n,s,2^(s+1),C.val,T.val]))
      (shiftedResult w ell n (s+1)) (probe _ C T O z):=by
  let v:Fin 7→ℕ:=![w,ell,n,s,2^(s+1),C.val,T.val]
  let bs:=(BitStream.low (s+1) O.val []).reverse
  let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree z)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) bs
  let m:=NativeBinary.memory xs
  have len:bs.length=s+1:=by simp only [bs,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  have correct:=shifted_source_output (.var 0) (.var 1) (.var 2) ((Term.var 3).plus (.constant 1))
    (.var 4) (.var 5) (.var 6) (.var 7) (extend v O.val)
    f hm degree rfl C T O rfl rfl rfl rfl z bs (by change s+1=bs.length;exact len.symm)
  dsimp only at correct
  rw [len] at correct
  have body_:rep f hm degree (rows 0 m (endpointBody.rows (extend v O.val)))
      (shiftedResult w ell n (s+1)) (probe _ C T O z):=by
    rw [endpointBody]
    exact correct
  have input:view m 0 (s+1)=bs:=by
    have prefix_:view m 0 bs.length=bs:=
      (view_split m 0 bs (PermissionJetInverseSource.file ell (array f hm degree z)
        (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)) (memory_view xs)).1
    simpa only [len] using prefix_
  have selected:=NativeFieldChoice.value endpointBody (.var 3) (.var 4) (.constant 0) endpointLive
    v O.val m le_rfl (ZMod.val_lt O) input
  have live:endpointLive.eval v=shiftedResult w ell n (s+1)+NativeJetStore.size w ell (n+1):=by
    rw [endpointLive]
    simp only [Term.plus,Term.eval,Bin.eval,shifted_result,NativeJetStore.sizeT,Term.times_value]
    rfl
  have capbound:=NativeFieldChoice.live_bound endpointBody (.var 4) endpointLive v
  rw [live] at capbound
  dsimp only
  rw [endpointFamily]
  intro q i hq hi
  apply Eq.trans ?_ (body_ q i hq hi)
  apply view_congr
  intro j hj
  apply selected
  have span:=after w (shiftedResult w ell n (s+1)) _ _
    (PermissionCoordinateGrid.address_lt _ _ _ _ hq hi)
  change shiftedResult w ell n (s+1)+w*(q*(n+1)+i)+w≤
    shiftedResult w ell n (s+1)+NativeJetStore.size w ell (n+1) at span
  unfold slot
  omega

theorem binary_endpoint_file:
    ∃D:ReductionLanguages.Decider,∃out:Fin D.k,∃compute:ReductionLanguages.Input→ReductionLanguages.Input,∃A c:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>A*(N+1)^c) ∧
      ∀(w ell n s:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (C T O:Word (s+1)) (z:AlgebraWord f w ell),
        let bs:=(BitStream.low (s+1) O.val []).reverse
        let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree z)
          (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) bs
        let source:=RawFamily.binarySource (by decide : 7≤252) ![w,ell,n,s,2^(s+1),C.val,T.val] xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q:Fin ell) (i:Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (shiftedResult w ell n (s+1)) (n+1) q i) w=
            encode w (coord (basis f hm degree) w (readJet ell q (probe _ C T O z)) i):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=RawFamily.array_files endpointFamily (by decide)
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n s f hm degree C T O z
  dsimp only
  intro q i
  let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree z)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) ((BitStream.low (s+1) O.val []).reverse)
  have file_:=values ![w,ell,n,s,2^(s+1),C.val,T.val] xs (slot w (shiftedResult w ell n (s+1)) (n+1) q i) w
  exact file_.trans (((binary_endpoint_source f hm degree C T O z) q i q.isLt i.isLt).trans
    (congrArg (encode w) (component f hm degree _ q i)))

#print axioms binary_endpoint_source
#print axioms binary_endpoint_file
end Paper7.NativeCauchyMachine
