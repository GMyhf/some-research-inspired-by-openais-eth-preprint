import Paper7.NativePacketPublicPaths
import Paper7.NativeFamilyClosedOracle

/-! The original raw choices and the fresh threshold bits form the
actual source of one fixed physical predicate. Every original coordinate
is selected by its two unchanged creation-basis indices. -/
namespace Paper7.NativePacketPublicSource
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors NativeWordJet
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  ReductionLanguages CircuitLanguages CircuitLanguages.Preparation
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial
attribute [local instance] Classical.propDecidable

theorem canonical_coordinates (O:Input→ℕ) (canonical:CountCompiler.IsCount O):
    ∃C e:ℕ,∀(f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (_printed:Printed L s) (small:d<a) (T:Word (a+1)) (_active:Active d T)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g)
    (z:NativeWords.Word (NativeOrder.Coeff f ell) w) (H groupWidth:ℕ)
    (_width:∀h r k,dense β p h r k<2^H) (_groupFit:groups≤2^(groupWidth+1)) (q:Fin ell) (i:Fin (n+1)),
    let v:=NativePacketWeight.parameters w ell n a d N K H groupWidth g.val groups
      (L.rows p g) (NativePacketWeight.choiceWidth d K) T.val
    let pv:=NativePacketThreshold.values v q.val i.val
    let pre:=publicFile f hm degree L s β p g order x z H groupWidth
    (O (NativeBoolean.BinaryCode.query (NativeFamilyClosedQuery.closed family privateT flagT C e pv pre)):Word w)=
      NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w ((finCongr degree).symm i,q)
        (SelectedPacket.entry L s small T z β p g x):=by
  obtain ⟨C,e,meaning⟩:=NativeFamilyClosedQuery.canonical family O canonical
  refine ⟨C,e,?_⟩
  intro f hm n degree w ell a B d groups K N G L s printed small T active β p g order x z H groupWidth width groupFit q i
  dsimp only
  rw [meaning]
  exact paths f hm degree L s printed small T active β p g order x z H groupWidth width groupFit q i

#print axioms canonical_coordinates
end Paper7.NativePacketPublicSource
