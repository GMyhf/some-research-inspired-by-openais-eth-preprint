import Paper7.NativePacketThreshold

/-! The original raw choices and the fresh threshold bits form the
actual source of one fixed physical predicate. Every original coordinate
is selected by its two unchanged creation-basis indices. -/
namespace Paper7.NativePacketThreshold
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors NativeWordJet
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial
attribute [local instance] Classical.propDecidable

theorem paths (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (printed:Printed L s) (small:d<a) (T:Word (a+1)) (active:Active d T)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g)
    (z:NativeWords.Word (NativeOrder.Coeff f ell) w) (H groupWidth:ℕ)
    (width:∀h r k,dense β p h r k<2^H) (groupFit:groups≤2^(groupWidth+1)) (q:Fin ell) (i:Fin (n+1)):
    let v:=NativePacketWeight.parameters w ell n a d N K H groupWidth g.val groups
      (L.rows p g) (NativePacketWeight.choiceWidth d K) T.val
    let pv:=values v q.val i.val
    let test:=fun (u:PacketCount.Raw L p g K) (y:Fin w→Bool)=>
      rows 0 (NativeBinary.memory (BitStream.low w (FiniteThreshold.number y) []++
        NativePacketWeight.originalFile f hm degree L s β p g order x (equiv (AdjoinRoot f) w ell z)
          H groupWidth (NativePacketWeight.choiceWidth d K) (fun i=>FiniteThreshold.number (u i))))
        (family.rows pv) (flagT.eval pv)
    NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w ((finCongr degree).symm i,q)
        (SelectedPacket.entry L s small T z β p g x)=
      (Nat.card {uy:PacketCount.Raw L p g K×(Fin w→Bool)//test uy.1 uy.2=true}:Word w):=by
  dsimp only
  simp_rw [accepts f hm degree L s printed small T active β p g order x _ _ z H groupWidth width groupFit q i,
    decide_eq_true_eq]
  exact PacketCount.binary_paths L s small T (NativeOrder.twoBasis hm (by omega) ell) z β p g x _

#print axioms paths
end Paper7.NativePacketThreshold
