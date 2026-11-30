import Paper7.NativePacketPrivateBits

/-! The public prefix contains precisely the original coefficient,
argument, symbol, address and observed-input fields. It is independent
of every private choice and every threshold guess. -/
namespace Paper7.NativePacketPublicSource
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors NativeOriginalFilteredMoment NativeWordJet
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

noncomputable def commonFile (f:TruncatedProbeMenu.Base[X]) {n:ℕ}
    {w a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (H groupWidth:ℕ):List Bool:=
  NativeSourceProduct.sourceFile a N groupWidth H K (2^(d+1)) groups
    (NativeOriginalSourceProduct.columns L p g order) (bits L p g order x.2)
    (s p false).val (s p true).val (NativeOriginalSourceProduct.denseNat β p)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)++
  (NativeMoment.indexFile (a+1) (L.rows p g)
    (NativeMoment.natFile (fun i=>(G.rowSlot p (L.rowAt p ⟨g,i⟩)).val))++NativeMoment.flagFile (L.rows p g)
      (NativeMoment.boolFile x.1))

noncomputable def payloadFile (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (z:NativeWords.Word (NativeOrder.Coeff f ell) w):List Bool:=
  PermissionJetInverseSource.file ell (array f hm degree (equiv (AdjoinRoot f) w ell z))
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)

noncomputable def publicFile (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g) (x:PBits L p g)
    (z:NativeWords.Word (NativeOrder.Coeff f ell) w) (H groupWidth:ℕ):List Bool:=
  payloadFile f hm degree z++commonFile (n:=n) (w:=w) f L s β p g order x H groupWidth

theorem parts (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g) (x:PBits L p g)
    (z:NativeWords.Word (NativeOrder.Coeff f ell) w) (H groupWidth:ℕ) (T:Word (a+1)) (q i:ℕ):
    let v:=NativePacketWeight.parameters w ell n a d N K H groupWidth g.val groups
      (L.rows p g) (NativePacketWeight.choiceWidth d K) T.val
    let pv:=NativePacketThreshold.values v q i
    (commonFile (n:=n) (w:=w) f L s β p g order x H groupWidth).length=choicesT.eval pv ∧
    (payloadFile f hm degree z).length=payloadT.eval pv ∧
    ∀u:PacketCount.Raw L p g K,
      NativePacketWeight.originalFile f hm degree L s β p g order x (equiv (AdjoinRoot f) w ell z)
        H groupWidth (NativePacketWeight.choiceWidth d K) (fun i=>FiniteThreshold.number (u i))=
      commonFile (n:=n) (w:=w) f L s β p g order x H groupWidth++
        (NativeMoment.indexFile (PacketCount.bits d K) (L.rows p g)
          (NativeMoment.natFile (fun i=>FiniteThreshold.number (u i)))++payloadFile f hm degree z):=by
  let v:=NativePacketWeight.parameters w ell n a d N K H groupWidth g.val groups
    (L.rows p g) (NativePacketWeight.choiceWidth d K) T.val
  let front:=NativeSourceProduct.sourceFile a N groupWidth H K (2^(d+1)) groups
    (NativeOriginalSourceProduct.columns L p g order) (bits L p g order x.2)
    (s p false).val (s p true).val (NativeOriginalSourceProduct.denseNat β p)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  have frontLen:front.length=NativePacketWeight.sourceT.eval v:=by
    rw [NativePacketWeight.source_value]
    exact (NativeSourceProduct.raw a N groupWidth H K (2^(d+1)) groups
      (NativeOriginalSourceProduct.columns L p g order) (bits L p g order x.2)
      (s p false).val (s p true).val (NativeOriginalSourceProduct.denseNat β p)
      (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)).1
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [choicesT,Family.Window.term_value,NativePacketThreshold.arguments,
      NativePacketWeight.choices_value,NativePacketWeight.flags_value]
    change (front++(_++NativeMoment.flagFile (L.rows p g) _)).length=NativePacketWeight.sourceT.eval v+
      L.rows p g*(a+1)+L.rows p g
    simp only [List.length_append,NativeMoment.index_length,NativeMoment.flagFile,List.length_ofFn,frontLen]
    omega
  · rw [payloadT,NativeOriginalMatrix.payload_value]
    exact (PermissionJetInverseSource.raw ell (array f hm degree (equiv (AdjoinRoot f) w ell z))
      (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)).1
  · intro u
    simp only [NativePacketWeight.originalFile,NativePacketWeight.file,commonFile,payloadFile,List.append_assoc]
    rfl

#print axioms parts
end Paper7.NativePacketPublicSource
