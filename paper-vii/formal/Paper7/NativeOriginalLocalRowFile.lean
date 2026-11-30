import Paper7.NativeOriginalLocalRow
import Paper7.NativeMatrixRowBinaryFile

/-! The complete ordinary local-row file is stated directly in the
original creation ring and original two-level coefficient coordinates. -/
namespace Paper7.NativeOriginalLocalRow
open NativeBinary NativeCauchy NativePackets NativeCauchyMachine NativeWordJet
  NativeTiles FiniteTiles ModeLabels SelectedRows
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial
  CircuitLanguages NativeFinite MainReconstruction Polynomial
open scoped Polynomial BigOperators

theorem map_local {R S:Type} [CommRing R] [CommRing S] (φ:R≃+*S)
    {a B d groups:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (printed:Printed L s) (T:Word (a+1)) (z:R) (p:Fin B) (g:Fin groups)
    (i:Fin (L.rows p g)) (bits:Cols L p g→Bool):
    φ (localVal L s T z p g i bits)=localVal L s T (φ z) p g i bits:=by
  rw [local_sum L s printed,local_sum L s printed]
  simp only [map_sum,apply_ite,map_zero,weights,NativeWordJet.map_probe]

theorem binary_file:
    ∃D:ReductionLanguages.Decider,∃out:Fin D.k,∃compute:ReductionLanguages.Input→ReductionLanguages.Input,∃A c:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>A*(N+1)^c) ∧
      ∀(w ell n a B d groups N:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (G:Layout a B) (L:TileMap G d groups) (s:Symbols B groups) (_printed:Printed L s)
        (T:Word (a+1)) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g))
        (order:Fin N≃Cols L p g) (bits:Cols L p g→Bool) (z:NativeWords.Word (NativeOrder.Coeff f ell) w),
        let xs:=NativeMatrixRow.sourceFile a (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val
          (fun j=>(G.colSlot p (L.colAt p ⟨g,order j⟩)).val) (fun j=>bits (order j))
          (PermissionJetInverseSource.file ell (originalArray f hm degree z)
            (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
        let source:=RawFamily.binarySource (by decide : 7≤252) ![w,ell,n,a,2^a,T.val,N] xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q:Fin ell) (h:Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (NativeMatrixRow.accumulator w ell n a N) (n+1) q h) w=
            encode w (NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w
              ((finCongr degree).symm h,q) (localVal L s T z p g i bits)):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=RawFamily.array_files NativeMatrixRow.machineFamily (by decide)
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n a B d groups N f hm degree G L s printed T p g i order bits z
  dsimp only
  intro q h
  let xs:=NativeMatrixRow.sourceFile a (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val
    (fun j=>(G.colSlot p (L.colAt p ⟨g,order j⟩)).val) (fun j=>bits (order j))
    (PermissionJetInverseSource.file ell (originalArray f hm degree z)
      (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
  have file_:=values ![w,ell,n,a,2^a,T.val,N] xs
    (slot w (NativeMatrixRow.accumulator w ell n a N) (n+1) q h) w
  have original:=source_output f hm degree L s printed T p g i order bits (equiv (AdjoinRoot f) w ell z)
  dsimp only at original
  rw [original_array,←map_local (equiv (AdjoinRoot f) w ell) L s printed] at original
  have coordinates:=(original q h q.isLt h.isLt).trans
    (congrArg (encode w) (component f hm degree _ q h))
  rw [original_coordinate] at coordinates
  exact file_.trans coordinates

#print axioms binary_file
end Paper7.NativeOriginalLocalRow
