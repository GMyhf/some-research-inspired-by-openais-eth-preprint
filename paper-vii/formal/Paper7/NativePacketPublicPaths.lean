import Paper7.NativePacketPublicAccepts
import Paper7.NativePacketPrivateCount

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

def privateT:Term 19:=choiceSizeT.plus (.var 0)

theorem paths (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (printed:Printed L s) (small:d<a) (T:Word (a+1)) (active:Active d T)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g)
    (z:NativeWords.Word (NativeOrder.Coeff f ell) w) (H groupWidth:ℕ)
    (width:∀h r k,dense β p h r k<2^H) (groupFit:groups≤2^(groupWidth+1)) (q:Fin ell) (i:Fin (n+1)):
    let v:=NativePacketWeight.parameters w ell n a d N K H groupWidth g.val groups
      (L.rows p g) (NativePacketWeight.choiceWidth d K) T.val
    let pv:=NativePacketThreshold.values v q.val i.val
    let pre:=publicFile f hm degree L s β p g order x z H groupWidth
    (Nat.card {u:Fin (privateT.eval pv)→Bool//
      rows 0 (NativeBinary.memory (pre++List.ofFn u)) (family.rows pv) (flagT.eval pv)=true}:Word w)=
      NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w ((finCongr degree).symm i,q)
        (SelectedPacket.entry L s small T z β p g x):=by
  let v:=NativePacketWeight.parameters w ell n a d N K H groupWidth g.val groups
    (L.rows p g) (NativePacketWeight.choiceWidth d K) T.val
  let pv:=NativePacketThreshold.values v q.val i.val
  let pre:=publicFile f hm degree L s β p g order x z H groupWidth
  have len:privateT.eval pv=L.rows p g*PacketCount.bits d K+w:=by
    simp only [privateT,choiceSizeT,Term.plus,Term.times_value,Term.eval,Bin.eval]
    rfl
  have reindex:=NativePacketPrivateBits.reindex (L.rows p g) (PacketCount.bits d K) w
    (privateT.eval pv) len (fun xs=>rows 0 (NativeBinary.memory (pre++xs)) (family.rows pv) (flagT.eval pv)=true)
  dsimp only
  rw [reindex]
  apply Eq.trans ?_ (PacketCount.binary_paths L s small T (NativeOrder.twoBasis hm (by omega) ell) z β p g x _).symm
  apply congrArg (fun c:ℕ=>(c:Word w))
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro u
  have per:=accepts f hm degree L s printed small T active β p g order x u.1 u.2 z H groupWidth width groupFit q i
  dsimp only at per
  rw [per,decide_eq_true_eq]

#print axioms paths
end Paper7.NativePacketPublicSource
