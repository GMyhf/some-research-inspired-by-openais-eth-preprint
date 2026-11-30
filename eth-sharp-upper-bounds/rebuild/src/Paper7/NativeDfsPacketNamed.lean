import Paper7.NativeDfsPacketCaptured
import Paper7.NativeDfsReplayPrepared

/-! Uniform compilation of a supplied genuine packet-data printer
precedes the one fixed deterministic replay. The polynomial work
and space are measured in the printer's original input length. -/
noncomputable section
namespace Paper7.NativeDfsPacket
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows SelectedPacket
open NativeOriginalSourceFactors NativeWordJet NativePacketPublicSource Iteration
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
open PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators Polynomial
attribute [local instance] Classical.propDecidable

theorem named (D:Decider) (o:Fin D.k) (data:Input→Input) (K r:ℕ) (writes:PrintsWithin D o data (fun z=>K*(z+1)^r)):
    ∃Z:Decider,∃b:Fin Z.k,∃C e:ℕ,∀(f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (printed:Printed L s) (small:d<a) (T:Word (a+1)) (active:Active d T)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g) (x:PBits L p g)
    (z:NativeWords.Word (NativeOrder.Coeff f ell) w) (H groupWidth:ℕ) (raw:Input),
    (∀h r k,dense β p h r k<2^H) → groups≤2^(groupWidth+1) →
    let vs:=NativePacketWeight.parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) (NativePacketWeight.choiceWidth d K) T.val
    let xs:=publicFile f hm degree L s β p g order x z H groupWidth
    let count:=2^(L.rows p g*PacketCount.bits d K);let cost:=C*(raw.1+1)^e
    let bytes:=PermissionCoordinateInput.xBlock w ell (n+1) (array f hm degree (equiv (AdjoinRoot f) w ell (entry L s small T z β p g x)))
    data raw=RawFamily.binarySource (by decide:17≤252) vs xs →
      ∃t,t≤(count+1)*cost ∧ NativeDfsReplayExport.Saved direct shape.acc shape.cell Z b raw t cost bytes:=by
  obtain ⟨D₂,o₂,f₂,A₂,d₂,prep,render⟩:=NativeDfsReplayExport.Request.framed_printed (by decide:17≤252) [false] (shape.payload.plus shape.common)
  obtain ⟨A,i,both⟩:=NativeGraphProgram.composed writes prep
  let Z:=call D o D₂;let b:=Preparation.slot o o₂
  obtain ⟨C,e,run_⟩:=NativeDfsReplayExport.prepared direct shape.acc shape.cell Z b (f₂∘data) A i both
  refine ⟨Z,b,C,e,?_⟩;intro f hm n degree w ell a B d groups K N G L s printed small T active β p g order x z H gw raw fits gfit v xs count cost bytes input_
  let m:=memory (false::xs);let bank:=iterateRows (direct.rows v) m;let p₀:=count-1
  have pos:0<count:=Nat.two_pow_pos _;have last_:p₀+1=count:=Nat.sub_add_cancel pos
  obtain ⟨ini,flags,ls,arr⟩:=captured f hm degree L s printed small T active β p g order x z H gw fits gfit
  have more (j:ℕ) (hj:j<p₀):bank (j+1) 0=false:=(flags j (by change j<count;omega)).trans (decide_eq_false (by change j+1≠count;omega))
  have stop:bank (p₀+1) 0=true:=(flags p₀ (by change p₀<count;omega)).trans (decide_eq_true last_)
  have source:= (congrArg f₂ input_).trans (render v xs ls)
  obtain ⟨t,charge,end_⟩:=run_ raw v (false::xs) p₀ source ini more stop
  rw [show p₀+2=count+1 by omega] at charge
  change NativeDfsReplayExport.Saved direct shape.acc shape.cell Z b raw t cost (view (bank (p₀+1)) _ _) at end_
  rw [last_] at end_
  change view (bank count) (shape.acc.eval v) (shape.cell.eval v)=bytes at arr
  exact ⟨t,charge,arr ▸ end_⟩

end Paper7.NativeDfsPacket
#print axioms Paper7.NativeDfsPacket.named
