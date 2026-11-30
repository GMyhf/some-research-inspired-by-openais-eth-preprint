import Paper7.NativePacketPublicData

/-! The original raw choices and the fresh threshold bits form the
actual source of one fixed physical predicate. Every original coordinate
is selected by its two unchanged creation-basis indices. -/
namespace Paper7.NativePacketPublicSource
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors NativeWordJet
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial
attribute [local instance] Classical.propDecidable

theorem accepts (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (printed:Printed L s) (small:d<a) (T:Word (a+1)) (active:Active d T)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (u:PacketCount.Raw L p g K) (y:Fin w→Bool)
    (z:NativeWords.Word (NativeOrder.Coeff f ell) w) (H groupWidth:ℕ)
    (width:∀h r k,dense β p h r k<2^H) (groupFit:groups≤2^(groupWidth+1)) (q:Fin ell) (i:Fin (n+1)):
    let v:=NativePacketWeight.parameters w ell n a d N K H groupWidth g.val groups
      (L.rows p g) (NativePacketWeight.choiceWidth d K) T.val
    let pv:=NativePacketThreshold.values v q.val i.val
    let pre:=publicFile f hm degree L s β p g order x z H groupWidth
    rows 0 (NativeBinary.memory (pre++List.ofFn (NativePacketPrivateBits.bits u y)))
      (family.rows pv) (flagT.eval pv)=
      decide (PacketCount.Valid L s u ∧ FiniteThreshold.number y<
        (NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w ((finCongr degree).symm i,q)
          (PacketCount.weight L s small T z β p g x (PacketCount.readChoices L s u))).val):=by
  let v:=NativePacketWeight.parameters w ell n a d N K H groupWidth g.val groups
    (L.rows p g) (NativePacketWeight.choiceWidth d K) T.val
  let pv:=NativePacketThreshold.values v q.val i.val
  let common:=commonFile (n:=n) (w:=w) f L s β p g order x H groupWidth
  let pay:=payloadFile f hm degree z
  let picks:=NativeMoment.indexFile (PacketCount.bits d K) (L.rows p g)
    (NativeMoment.natFile (fun i=>FiniteThreshold.number (u i)))
  let ys:=BitStream.low w (FiniteThreshold.number y) []
  have sections:=parts f hm degree L s β p g order x z H groupWidth T q.val i.val
  have pickLen:picks.length=choiceSizeT.eval pv:=by
    rw [NativeMoment.index_length]
    simp only [choiceSizeT,Term.times_value,Term.plus,Term.eval,Bin.eval]
    rfl
  have thresholdLen:ys.length=pv 0:=by
    change (BitStream.low w (FiniteThreshold.number y) []).length=w
    simp only [BitStream.low_length,List.length_nil,Nat.add_zero]
  have rotated:=source pv pay common picks ys sections.2.1 sections.1 pickLen thresholdLen
  have joined:common++(picks++pay)=
      NativePacketWeight.originalFile f hm degree L s β p g order x (equiv (AdjoinRoot f) w ell z)
        H groupWidth (NativePacketWeight.choiceWidth d K) (fun i=>FiniteThreshold.number (u i)):=
    (sections.2.2 u).symm
  rw [joined] at rotated
  dsimp only
  rw [NativePacketPrivateBits.file]
  exact rotated.trans (NativePacketThreshold.accepts f hm degree L s printed small T active β p g order x u y z H groupWidth width groupFit q i)

#print axioms accepts
end Paper7.NativePacketPublicSource
