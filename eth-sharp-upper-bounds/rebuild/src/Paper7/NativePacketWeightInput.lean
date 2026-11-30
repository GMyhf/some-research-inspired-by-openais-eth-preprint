import Paper7.NativePacketWeightRow
import Paper7.NativePacketWeightSourceFields

/-! This input contract only describes the actual original finite bits.
It supplies neither a row value nor a decoded answer. The finite serializer
below realizes every field at the caller's generated address. -/
namespace Paper7.NativePacketWeight
open NativeBinary NativeCauchy NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors NativeOriginalFilteredMoment
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

structure Input (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (z:AlgebraWord f w ell) (H groupWidth choiceWidth:ℕ) (T:Word (a+1))
    (m:ℤ→Bool) (codes:Fin (L.rows p g)→ℕ):Prop where
  source:view m 0 (sourceT.eval (parameters w ell n a d N K H groupWidth g.val groups
      (L.rows p g) choiceWidth T.val))=
    NativeSourceProduct.sourceFile a N groupWidth H K (2^(d+1)) groups
      (NativeOriginalSourceProduct.columns L p g order) (bits L p g order x.2)
      (s p false).val (s p true).val (NativeOriginalSourceProduct.denseNat β p)
      (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  rowFields:∀i:Fin (L.rows p g),view m
      (rowsT.eval (parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val)+(a+1)*i.val)
      (a+1)=(BitStream.low (a+1) (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val []).reverse
  flags:∀i:Fin (L.rows p g),m
      (flagsT.eval (parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val)+i.val:ℕ)=x.1 i
  choices:∀i:Fin (L.rows p g),view m
      (choicesT.eval (parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val)+(choiceWidth+1)*i.val)
      (choiceWidth+1)=(BitStream.low (choiceWidth+1) (codes i) []).reverse
  payload:view m
      (payloadT.eval (parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val))
      (w*(ell*(n+1)+(n+1)))=PermissionJetInverseSource.file ell (array f hm degree z)
        (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)

noncomputable def originalFile (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (z:AlgebraWord f w ell) (H groupWidth choiceWidth:ℕ) (codes:Fin (L.rows p g)→ℕ):List Bool:=
  file a (L.rows p g) choiceWidth
    (NativeSourceProduct.sourceFile a N groupWidth H K (2^(d+1)) groups
      (NativeOriginalSourceProduct.columns L p g order) (bits L p g order x.2)
      (s p false).val (s p true).val (NativeOriginalSourceProduct.denseNat β p)
      (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
    (PermissionJetInverseSource.file ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
    (NativeMoment.natFile (fun i=>(G.rowSlot p (L.rowAt p ⟨g,i⟩)).val))
    (NativeMoment.boolFile x.1) (NativeMoment.natFile codes)

theorem input_file (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (z:AlgebraWord f w ell) (H groupWidth choiceWidth:ℕ) (T:Word (a+1))
    (codes:Fin (L.rows p g)→ℕ):
    let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
    let xs:=originalFile f hm degree L s β p g order x z H groupWidth choiceWidth codes
    xs.length=inputT.eval v ∧
      Input f hm degree L s β p g order x z H groupWidth choiceWidth T (NativeBinary.memory xs) codes:=by
  let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
  let front:=NativeSourceProduct.sourceFile a N groupWidth H K (2^(d+1)) groups
    (NativeOriginalSourceProduct.columns L p g order) (bits L p g order x.2)
    (s p false).val (s p true).val (NativeOriginalSourceProduct.denseNat β p)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  let payload:=PermissionJetInverseSource.file ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  have frontLen:front.length=sourceT.eval v:=by
    rw [source_value]
    exact (NativeSourceProduct.raw a N groupWidth H K (2^(d+1)) groups
      (NativeOriginalSourceProduct.columns L p g order) (bits L p g order x.2)
      (s p false).val (s p true).val (NativeOriginalSourceProduct.denseNat β p)
      (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)).1
  have payloadLen:payload.length=w*(ell*(n+1)+(n+1)):=
    (PermissionJetInverseSource.raw ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)).1
  have flagAt:flagsT.eval v=front.length+L.rows p g*(a+1):=by rw [flags_value,←frontLen];rfl
  have choiceAt:choicesT.eval v=front.length+L.rows p g*(a+1)+L.rows p g:=by rw [choices_value,flagAt];rfl
  have payloadAt:payloadT.eval v=front.length+L.rows p g*(a+1)+L.rows p g+L.rows p g*(choiceWidth+1):=by
    rw [payload_value,choiceAt];rfl
  have data:=raw a (L.rows p g) choiceWidth front payload
    (NativeMoment.natFile (fun i=>(G.rowSlot p (L.rowAt p ⟨g,i⟩)).val))
    (NativeMoment.boolFile x.1) (NativeMoment.natFile codes)
  obtain ⟨len,_,source,rf,flags,cf,pay⟩:=data
  refine ⟨?_,⟨?_,?_,?_,?_,?_⟩⟩
  · dsimp only
    rw [input_value,payloadAt]
    exact len.trans (by rw [payloadLen];rfl)
  · dsimp only
    rw [←frontLen]
    exact source
  · intro i
    change view _ (sourceT.eval v+(a+1)*i.val) (a+1)=_
    rw [←frontLen]
    simpa only [NativeMoment.natFile,dif_pos i.isLt] using rf i.val i.isLt
  · intro i
    change NativeBinary.memory _ (flagsT.eval v+i.val:ℕ)=_
    rw [flagAt]
    simpa only [NativeMoment.boolFile,dif_pos i.isLt] using flags i.val i.isLt
  · intro i
    change view _ (choicesT.eval v+(choiceWidth+1)*i.val) (choiceWidth+1)=_
    rw [choiceAt]
    simpa only [NativeMoment.natFile,dif_pos i.isLt] using cf i.val i.isLt
  · change view _ (payloadT.eval v) (w*(ell*(n+1)+(n+1)))=payload
    rw [payloadAt,←payloadLen]
    exact pay

#print axioms input_file
end Paper7.NativePacketWeight
