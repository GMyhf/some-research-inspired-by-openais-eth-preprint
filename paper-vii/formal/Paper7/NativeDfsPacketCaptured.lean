import Paper7.NativeDfsPacketDirect
import Paper7.NativeDfsPacketHistories
import Paper7.NativeJetArrayFile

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

theorem captured (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (printed:Printed L s) (small:d<a) (T:Word (a+1)) (active:Active d T)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g) (x:PBits L p g)
    (z:NativeWords.Word (NativeOrder.Coeff f ell) w) (H groupWidth:ℕ)
    (fits:∀h r k,dense β p h r k<2^H) (groupFit:groups≤2^(groupWidth+1)):
    let v:=NativePacketWeight.parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) (NativePacketWeight.choiceWidth d K) T.val
    let input:=NativeBinary.memory (false::publicFile f hm degree L s β p g order x z H groupWidth)
    let count:=2^(L.rows p g*PacketCount.bits d K)
    let bank:=iterateRows (direct.rows v) input
    input 0=false ∧ (∀j<count,bank (j+1) 0=decide (j+1=count)) ∧
      (publicFile f hm degree L s β p g order x z H groupWidth).length=(shape.payload.plus shape.common).eval v ∧
      view (bank count) (shape.acc.eval v) (shape.cell.eval v)=PermissionCoordinateInput.xBlock w ell (n+1)
        (array f hm degree (equiv (AdjoinRoot f) w ell (entry L s small T z β p g x))):=by
  let v:=NativePacketWeight.parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) (NativePacketWeight.choiceWidth d K) T.val
  let bs:=payloadFile f hm degree z;let cs:=commonFile (w:=w) (n:=n) f L s β p g order x H groupWidth
  let count:=L.rows p g*PacketCount.bits d K
  have guesses:shape.guesses.eval v=count:=by rw [show shape.guesses=(Term.var 13).times ((Term.var 14).plus (.constant 1)) from rfl,Term.times_value];rfl
  have sameParams:Family.Window.args args v=v:=rfl
  obtain ⟨lc,lb,file_⟩:=parts f hm degree L s β p g order x z H groupWidth T 0 0
  have lcs:cs.length=shape.common.eval v:=by simpa only [choicesT,Family.Window.term_value,NativePacketThreshold.arguments] using lc
  have lbs:bs.length=shape.payload.eval v:=lb
  let φ:=equiv (AdjoinRoot f) w ell
  let val_:=fun j=>φ (term L s small T z β p g x j)
  have each_ (j:ℕ) (_hj:j<2^shape.guesses.eval v):rep f hm degree
      (rows 0 (NativeBinary.memory (cs++BitStream.low (shape.guesses.eval v) j []++bs)) (NativePacketWeight.program.rows (Family.Window.args args v)))
      (shape.result.eval v) (val_ j):=by
    let u:=block (L.rows p g) (PacketCount.bits d K) j
    have data:=NativePacketWeight.raw_output f hm degree L s printed small T active β p g order x u z H groupWidth fits groupFit
    dsimp only at data
    have fileId:=file_ u
    change NativePacketWeight.originalFile f hm degree L s β p g order x (φ z) H groupWidth (NativePacketWeight.choiceWidth d K)
      (fun i=>FiniteThreshold.number (u i))=cs++(_++bs) at fileId
    rw [show NativeMoment.indexFile (PacketCount.bits d K) (L.rows p g) (NativeMoment.natFile (fun i=>FiniteThreshold.number (u i)))=BitStream.low count j [] from (mask_file _ _ _).symm] at fileId
    rw [sameParams,guesses,List.append_assoc,←fileId]
    change rep f hm degree _ (NativePacketWeight.accumulatorT.eval v) (φ (if PacketCount.Valid L s u then _ else 0))
    by_cases valid:PacketCount.Valid L s u
    · simpa only [if_pos valid] using data
    · simpa only [if_neg valid,map_zero] using data
  obtain ⟨init,flags,total⟩:=Shape.history shape NativePacketWeight.program args v f hm degree rfl bs cs lbs lcs val_ each_
  rw [guesses] at flags total
  have ring_sum:(∑j∈Finset.range (2^count),val_ j)=φ (entry L s small T z β p g x):=by
    change (∑j∈Finset.range (2^count),φ (term L s small T z β p g x j))=_
    exact (map_sum φ.toRingHom (term L s small T z β p g x) (Finset.range (2^count))).symm.trans
      (congrArg φ (all_choices L s small T z β p g x))
  rw [ring_sum] at total
  have cell:shape.cell.eval v=NativeJetStore.size w ell (n+1):=(Shape.values shape v).2.2.2.2.1
  refine ⟨init,flags,?_,?_⟩
  · change (bs++cs).length=shape.payload.eval v+shape.common.eval v;rw [List.length_append,lbs,lcs]
  · change view _ _ (shape.cell.eval v)=_;rw [cell];exact NativeJetArrayFile.represented f hm degree _ _ _ total

end Paper7.NativeDfsPacket
#print axioms Paper7.NativeDfsPacket.captured
