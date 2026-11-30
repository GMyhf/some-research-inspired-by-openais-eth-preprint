import Paper7.NativeTileCoefficientFile

/-! The actual ordinary file endpoint for a coefficient of the original
printed tile. Anchors, content, normalized stride and inverse arrays
are all computed from original slots and public dimensions. -/
namespace Paper7.NativeWordJet
open NativeBinary NativeCauchy FinitePrecision PermissionCompanionPolynomial
  PermissionJetProductCell PermissionJetRingRegisters CircuitLanguages NativeCauchyMachine Polynomial
  NativePackets NativeTiles FiniteTiles WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open scoped Polynomial

theorem map_tile {R S:Type} [CommRing R] [CommRing S] (φ:R≃+*S)
    {a B d groups:ℕ} {G:Layout a B} (L:TileMap G d groups) (small:d<a)
    (t:Word (a+1)) (z:R) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (r:Fin (2^(d+1))) (count:ℕ):
    φ (coefAt L small t z p g i r count)=coefAt L small t (φ z) p g i r count:=
  map_mode φ _ _ _ _ _ _

theorem original_tile_file:
    ∃D:ReductionLanguages.Decider,∃out:Fin D.k,∃compute:ReductionLanguages.Input→ReductionLanguages.Input,∃A c:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>A*(N+1)^c) ∧
      ∀(w ell n a B d groups:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (G:Layout a B) (L:TileMap G d groups) (small:d<a) (t:Word (a+1))
        (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (r:Fin (2^(d+1))) (count:ℕ)
        (_cross:¬(2:ℤ)^(d+1)∣gap t (anchor L small p g i r))
        (z:NativeWords.Word (NativeOrder.Coeff f ell) w),
        let xs:=NativeJetBinaryPower.sourceFile ell (originalArray f hm degree z)
          (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) []
        let source:=RawFamily.binarySource (by decide : 9≤252)
          ![w,ell,n,2^a,t.val,(G.rowSlot p (L.rowAt p ⟨g,i⟩)).val,r.val,2^(d+1),count] xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q:Fin ell) (j:Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (resultBase w ell n) (n+1) q j) w=
            encode w (NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w
              ((finCongr degree).symm j,q) (coefAt L small t z p g i r count)):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=RawFamily.array_files tileFamily (by decide)
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n a B d groups f hm degree G L small t p g i r count cross z
  dsimp only
  intro q j
  let v:Fin 9→ℕ:=![w,ell,n,2^a,t.val,(G.rowSlot p (L.rowAt p ⟨g,i⟩)).val,r.val,2^(d+1),count]
  let xs:=NativeJetBinaryPower.sourceFile ell (originalArray f hm degree z)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) []
  have file_:=values v xs (slot w (resultBase w ell n) (n+1) q j) w
  have computed:=tile_source_output f hm degree L small t p g i r count cross (equiv (AdjoinRoot f) w ell z)
  dsimp only at computed
  rw [original_array] at computed
  have output_:=(computed q j q.isLt j.isLt).trans
    (congrArg (encode w) (component f hm degree _ q j))
  rw [←map_tile,original_coordinate] at output_
  exact file_.trans output_

#print axioms original_tile_file
end Paper7.NativeWordJet
