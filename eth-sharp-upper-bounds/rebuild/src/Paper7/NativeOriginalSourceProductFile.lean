import Paper7.NativeOriginalSourceProduct
import Paper7.NativeOriginalCoordinateFile
import Paper7.AlgebraPacketReduction

/-! A single ordinary transducer returns the complete original source
product in the original immutable creation basis, from physical source
geometry, actual symbols, original bits and the binary exponent address. -/
namespace Paper7.NativeOriginalSourceProduct
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors NativeOriginalFilteredMoment NativeWordJet
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial
  CircuitLanguages NativeFinite MainReconstruction Polynomial
open scoped Polynomial

theorem map_source {R S:Type} [CommRing R] [CommRing S] (φ:R≃+*S)
    {a B d groups K:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (x:PBits L p g):
    φ (SelectedPacket.sourcePowers L s β p g x)=SelectedPacket.sourcePowers L s β p g x:=by
  simp only [SelectedPacket.sourcePowers,map_prod,apply_ite φ,map_pow,map_one,
    SelectedRows.measurement,map_sum,map_mul,map_natCast,SelectedRows.bitR,map_zero]

theorem binary_file:
    ∃D:ReductionLanguages.Decider,∃out:Fin D.k,∃compute:ReductionLanguages.Input→ReductionLanguages.Input,∃A c:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>A*(N+1)^c) ∧
      ∀(w ell n a B d groups K N:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (G:Layout a B) (L:TileMap G d groups) (s:Symbols B groups) (_small:d<a)
        (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
        (x:PBits L p g) (H groupWidth:ℕ),
        (∀h r k,dense β p h r k<2^H) → groups≤2^(groupWidth+1) →
        let v:Fin 13→ℕ:=![w,ell,n,a,d,N,K,H,2^(d+1),2^d,groupWidth,g.val,groups]
        let xs:=NativeSourceProduct.sourceFile a N groupWidth H K (2^(d+1)) groups
          (columns L p g order) (bits L p g order x.2) (s p false).val (s p true).val (denseNat β p)
          (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
        let source:=RawFamily.binarySource (by decide : 13≤252) v xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q:Fin ell) (i:Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (NativeSourceProduct.accumulator v) (n+1) q i) w=
            encode w (NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w
              ((finCongr degree).symm i,q)
              (SelectedPacket.sourcePowers L (R:=NativeWords.Word (NativeOrder.Coeff f ell) w) s β p g x)):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=RawFamily.array_files NativeSourceProduct.machineFamily (by decide)
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n a B d groups K N f hm degree G L s small β p g order x H groupWidth width groupFit
  dsimp only
  intro q i
  let v:Fin 13→ℕ:=![w,ell,n,a,d,N,K,H,2^(d+1),2^d,groupWidth,g.val,groups]
  let xs:=NativeSourceProduct.sourceFile a N groupWidth H K (2^(d+1)) groups
    (columns L p g order) (bits L p g order x.2) (s p false).val (s p true).val (denseNat β p)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  have file_:=values v xs (slot w (NativeSourceProduct.accumulator v) (n+1) q i) w
  have original:=original_output (w:=w) (ell:=ell) f hm degree L s small β p g order x H groupWidth width groupFit
  dsimp only at original
  rw [←map_source (equiv (AdjoinRoot f) w ell)] at original
  have coordinates:=(original q i q.isLt i.isLt).trans
    (congrArg (encode w) (component f hm degree _ q i))
  rw [original_coordinate] at coordinates
  exact file_.trans coordinates

#print axioms binary_file
end Paper7.NativeOriginalSourceProduct
