import Paper7.NormalBarrierSparseFirstPass
import Paper7.NormalBarrierPinnedTemplate
import Paper7.NormalBarrierTimedBatch
import Paper7.NormalBarrierDecodeMeaning

/-! Read the retained main bucket row; query each original witness bit
once at the same supplied modulus, then transpose those complete bucket
files to the count and all full original witness words. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.Isolation.SparseSecondPass
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NativeDfsActive CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open ExtensionNetwork TruncatedNetwork OwnedTemplateFiles QuotientRecovery OwnedLocals
attribute [local irreducible] Prints Computes

structure Input (C : ℕ) where
  original : SparseFirstPass.Input C
  prime : ℕ
  positive : 0<prime
  main : Fin prime→Bool
def Input.source (a : Input C):Word:=pair (pair (tally a.prime) (List.ofFn a.main)) a.original.source
def Input.trial (a : Input C):TruncatedNetwork.Ready C:=
  ⟨⟨a.original.host,a.prime,a.positive⟩,a.original.hidden,a.original.privateBound,a.original.root⟩
def Input.w (a : Input C):=a.original.host.width
def Input.gas (K : ℕ) (a : Input C):=a.original.gas K
def Input.decoder (a : Input C):DecodeFile.Input where
  p:=a.prime
  w:=a.w
  main:=a.main
  rows j r:=decide (fold (OwnedIsolation.rootVector (pin a.original.host.model j) a.prime) a.prime r.val≠0)
def Input.row (a : Input C) (j : Fin a.w):Word:=(BestRowFile.record (pin a.original.host.model j) a.prime).bits

def Input.answer (a : Input C):Word:=a.decoder.answer
abbrev Item (C : ℕ):=At (Input.w (C:=C))
def Item.source (C : ℕ):=indexed (Input.source (C:=C)) Input.w
def Item.pinned (a : Item C):TruncatedNetwork.Pinned C:=⟨a.1.trial,a.2⟩

theorem Item.request (C : ℕ) : Prints (Item.source C) (TruncatedNetwork.Pinned.source ∘ Item.pinned):=
  ((copy (Item.source C)).first.second.first.both (copy (Item.source C)).first.first.first).both
    (copy (Item.source C)).second

theorem Input.all_rows (a : Input C) :
    (List.ofFn (fun j:Fin a.w=>pair (a.row j) [])).flatten=table a.row := by
  rw [List.ofFn_eq_map,←List.flatMap_def,←frames_spelling]

theorem finish (C : ℕ) : Prints (fun a:Input C=>pair (table a.row) a.source) Input.answer := by
  let src:=fun a:Input C=>pair (table a.row) a.source
  have prep:Prints src (DecodeFile.Input.source ∘ Input.decoder):=
    (copy src).second.first.second.both (copy src).first
  exact prep.then_ (DecodeFile.ordinary.reindex Input.decoder)

theorem ordinary (C : ℕ) : ∃K,DensePacketRing.Timed (Input.source (C:=C)) Input.answer (Input.gas K) := by
  obtain ⟨K,root⟩:=TruncatedNetwork.pinned_bucket C
  have fuel (a:Input C):0<a.gas K:=Nat.mul_pos (Nat.succ_pos _)
    (D1Budget.positive K a.original.host.graph.s a.original.host.graph.delta)
  have run_:DensePacketRing.Timed (Item.source C) (fun a=>a.1.row a.2) (Input.gas K ∘ Sigma.fst):=
    DensePacketRing.Timed.pre (Item.request C) (root.reindex Item.pinned) (fun a=>fuel a.1)
  have framed:=run_.after ((copy _).first.both (constant _ [])).computes (fun a=>fuel a.1)
  have cnt:Num (Input.source (C:=C)) Input.w:=
    count (fun a:Input C=>OwnedTemplateFiles.Mark.file ∘ a.original.host.mark) (copy Input.source).second.first.second.second
  have all_:DensePacketRing.Timed (Input.source (C:=C)) (fun a=>table a.row) (Input.gas K):=
    (DensePacketRing.Timed.many_all Input.w (fun a j=>pair (a.row j) []) cnt fuel framed).congr_ Input.all_rows
  exact ⟨K,all_.after (finish C).computes fuel⟩

end Paper7.NormalBarrier.Isolation.SparseSecondPass
#print axioms Paper7.NormalBarrier.Isolation.SparseSecondPass.ordinary
