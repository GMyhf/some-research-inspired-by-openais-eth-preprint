import Paper7.NormalBarrierBinaryPathSites
import Paper7.NormalBarrierBinaryPathGeometry
/-! Address each added tensor by its actual incident local bits. The
stored public file contains the modulus once. Three copy bits, both
state bundles, and the terminal functional are read in their own order. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath
open Fingerprint StatePath LiteralBasis QuadraticVerifier
open RankReduction.Tape (bit)
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators
attribute [local irreducible] Prints Computes
abbrev Added:=Tap⊕(Block⊕(StartPoint⊕(EndPoint⊕(Bool×Bool))))
def addedSource:Added→Word:=Common.marked Tap.source (Common.marked Block.prepared
  (Common.marked StartPoint.source (Common.marked EndPoint.source eqSource)))
def addedResult:Added→Word:=Sum.elim (fun a=>[a.bit]) (Sum.elim
  (fun a=>[bit (StatePath.entry (B a.w) (enough_states a.w) (multiplier a.z a.x a.j) a.s a.t)])
  (Sum.elim (fun a=>[a.bit]) (Sum.elim (fun a=>[a.bit]) eqOutput)))
theorem addedFile:Prints addedSource addedResult:=
  Common.files Tap.output (Common.files Block.stored_callback
    (Common.files StartPoint.output (Common.files EndPoint.output eqFile)))

variable {E S:Type} {w:ℕ}
abbrev AddedSite (w:ℕ):=Fin w⊕(Fin (groups w (bundleBits w))⊕Bool)
def added (H:Host E S w) (seed:Seed w) (y:BitPath.Assignment E w (bundleBits w)):AddedSite w→Added
  | .inl i=>.inl ⟨y (BitPath.old (H.wire i)),y (BitPath.stub i),y (BitPath.copy i)⟩
  | .inr (.inl j)=>.inr (.inl ⟨w,seed.1,fun i=>y (BitPath.copy i),j,BitPath.state y j.castSucc,BitPath.state y j.succ⟩)
  | .inr (.inr false)=>.inr (.inr (.inl ⟨w,BitPath.state y 0⟩))
  | .inr (.inr true)=>.inr (.inr (.inr (.inl ⟨w,seed.2,BitPath.state y (Fin.last _)⟩)))
theorem added_signal (H:Host E S w) (seed:Seed w) (y:BitPath.Assignment E w (bundleBits w)) (v:AddedSite w):
    addedResult (added H seed y v)=[bit (BitPath.signal H (B w) (enough_states w) (unitState w)
      (dual (B w) seed.2) seed.1 y (.inr v))]:=by
  rcases v with i|j|side
  · change [decide (_ ∧ _)]=[bit (if _ then (1:Bit) else 0)]
    by_cases h:y (BitPath.old (H.wire i))=y (BitPath.stub i) ∧ y (BitPath.old (H.wire i))=y (BitPath.copy i) <;>simp [h,bit]
  · rfl
  · cases side with
    | false=>
      change [decide (_=_)]=[bit (if _ then (1:Bit) else 0)]
      by_cases h:BitPath.state y 0=initial (enough_states w) (unitState w) <;>simp [h,bit]
    | true=>rfl
def actualRow (H:Host E S w) (seed:Seed w) (v:AddedSite w)
    (ps:Local (BitPath.endpoint (b:=bundleBits w) H) (Sum.inr v)):Added:=
  added H seed (BitPath.assembled (BitPath.endpoint (b:=bundleBits w) H) (Sum.inr v) ps) v
theorem row_reply (H:Host E S w) (seed:Seed w) (v:AddedSite w)
    (ps:Local (BitPath.endpoint (b:=bundleBits w) H) (Sum.inr v)):
    addedResult (actualRow H seed v ps)=[(graph H seed).table (.inr v) ps]:=by
  rw [actualRow,added_signal]
  let v':=BitPath.signal H (B w) (enough_states w) (unitState w) (dual (B w) seed.2) seed.1
    (BitPath.assembled (BitPath.endpoint (b:=bundleBits w) H) (Sum.inr v) ps) (.inr v)
  change [bit v']=[decide (v'≠0)]
  rcases field_zero_or_one v' with h|h <;>rw [h] <;>decide
def columnAsk (x y:Bool):Added:=.inr (.inr (.inr (.inr (x,y))))
theorem column_reply (x y:Bool):addedResult (columnAsk x y)=[decide (x=y)]:=rfl
abbrev PriorInput (a:ExtensionNetwork.Source) (v:ExtensionNetwork.Site a.graph):=Fin (a.hidden v)→Bool
def priorAsk (a:ExtensionNetwork.Source) (v:ExtensionNetwork.Site a.graph)
    (ps:Local (ExtensionNetwork.endpoint a.graph) v) (h:PriorInput a v):Gate:=
  ⟨_,a.accept v,Fin.append (ExtensionNetwork.readBits _ (ExtensionNetwork.portWord a.graph v ps)) h⟩
theorem prior_reply (a:ExtensionNetwork.Source) (v:ExtensionNetwork.Site a.graph)
    (ps:Local (ExtensionNetwork.endpoint a.graph) v) (h:PriorInput a v):
    gateResult (priorAsk a v ps h)=[a.model.table v ps h]:=rfl
theorem prior_local (a:ExtensionNetwork.Source) (v:ExtensionNetwork.Site a.graph)
    (ps:Local (ExtensionNetwork.endpoint a.graph) v):
    parity a.model v ps=∑h:PriorInput a v,if ((gateResult (priorAsk a v ps h)).head?==some true) then 1 else 0:=by
  unfold parity
  apply Finset.sum_congr rfl;intro h _
  rw [prior_reply];cases a.model.table v ps h <;>rfl
end Paper7.NormalBarrier.BinaryPath
#print axioms Paper7.NormalBarrier.BinaryPath.row_reply
#print axioms Paper7.NormalBarrier.BinaryPath.prior_reply
