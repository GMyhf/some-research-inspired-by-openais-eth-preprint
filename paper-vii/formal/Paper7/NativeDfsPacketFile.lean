import Paper7.NativeDfsPacketCaptured
import Paper7.NativeDfsReplayFile

/-! Direct deterministic evaluation of a frozen packet tensor from
its original public bytes. The exponential loop is over one bounded
code for each actual row. All output coordinates return together. -/
noncomputable section
namespace Paper7.NativeDfsPacket
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows SelectedPacket
open NativeOriginalSourceFactors NativeWordJet NativePacketPublicSource Iteration
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
open PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open scoped BigOperators Polynomial
attribute [local instance] Classical.propDecidable

theorem source_file:∃D:ReductionLanguages.Decider,∃o:Fin D.k,∃C e:ℕ,∀(f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (printed:Printed L s) (small:d<a) (T:Word (a+1)) (active:Active d T)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g) (x:PBits L p g)
    (z:NativeWords.Word (NativeOrder.Coeff f ell) w) (H groupWidth:ℕ),
    (∀h r k,dense β p h r k<2^H) → groups≤2^(groupWidth+1) →
    let v:=NativePacketWeight.parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) (NativePacketWeight.choiceWidth d K) T.val
    let xs:=publicFile f hm degree L s β p g order x z H groupWidth
    let source:=RawFamily.binarySource (by decide:17≤252) v xs
    let count:=2^(L.rows p g*PacketCount.bits d K);let space:=C*(source.1+1)^e
    let bytes:=PermissionCoordinateInput.xBlock w ell (n+1)
      (array f hm degree (equiv (AdjoinRoot f) w ell (entry L s small T z β p g x)))
    ∃t,t≤(count+1)*space ∧ NativeDfsReplayExport.Saved direct shape.acc shape.cell D o source t space bytes:=by
  obtain ⟨D,o,C,e,ordinary⟩:=NativeDfsReplayExport.standard (by decide:17≤252) [false] direct (shape.payload.plus shape.common) shape.acc shape.cell
  refine ⟨D,o,C,e,?_⟩;intro f hm n degree w ell a B d groups K N G L s printed small T active β p g order x z H groupWidth fits groupFit
  let v:=NativePacketWeight.parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) (NativePacketWeight.choiceWidth d K) T.val
  let xs:=publicFile f hm degree L s β p g order x z H groupWidth
  let count:=2^(L.rows p g*PacketCount.bits d K);let last:=count-1
  let m:=memory (false::xs);let bank:=iterateRows (direct.rows v) m
  have pos:0<count:=Nat.two_pow_pos _;have last_:last+1=count:=Nat.sub_add_cancel pos
  obtain ⟨ini,flags,length_,bytes⟩:=captured f hm degree L s printed small T active β p g order x z H groupWidth fits groupFit
  have more (j:ℕ) (hj:j<last):bank (j+1) 0=false:=
    (flags j (by change j<count;omega)).trans (decide_eq_false (by change j+1≠count;omega))
  have stop:bank (last+1) 0=true:=(flags last (by change last<count;omega)).trans (decide_eq_true last_)
  obtain ⟨t,charged,done_⟩:=ordinary v xs last length_ ini more stop
  have end_:last+2=count+1:=by omega
  rw [end_] at charged
  change NativeDfsReplayExport.Saved direct shape.acc shape.cell D o _ t _ (view (bank (last+1)) _ _) at done_
  rw [last_] at done_
  change view (bank count) (shape.acc.eval v) (shape.cell.eval v)=_ at bytes
  rw [bytes] at done_
  exact ⟨t,charged,done_⟩

end Paper7.NativeDfsPacket
#print axioms Paper7.NativeDfsPacket.source_file
