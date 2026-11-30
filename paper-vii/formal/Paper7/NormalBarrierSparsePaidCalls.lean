import Paper7.NormalBarrierPaidEntry
import Paper7.NormalBarrierSparseEntryCalls

/-! Actual candidate and original-bit pin calls for arbitrary finite
entry workspace. Representation lengths follow from the complete word
specification, independently of which local evaluator is used. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.Isolation.SparsePaidCalls
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.Storage
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open TruncatedNetwork SparseEntryCalls
attribute [local irreducible] Prints Computes

theorem first (C:ℕ) (T:SparseFirstPass.Input C→ℕ)
    (entries:EntryCost.TimeContract (firstInput (C:=C)) (T∘Sigma.fst)):
    ∃K,Paid (SparseFirstPass.Item.source C) (fun a=>a.1.row a.2) (firstGas K T∘Sigma.fst):=by
  obtain ⟨K,root⟩:=entries.run C 1 firstInput
    (fun a=>(SparseFirstPass.Item.ready a).native.root)
    (fun a=>(SparseFirstPass.Item.ready a).native.cap) (T∘Sigma.fst)
  have fuel (a:SparseFirstPass.Item C):0<firstGas K T a.1:=
    Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive K a.1.host.graph.s a.1.host.graph.delta)
  have prepared:=Paid.pre
    (Trial.prepared.reindex (fun a:SparseFirstPass.Item C=>(SparseFirstPass.Item.ready a).trial)) root fuel
  have coefficients:=prepared.congr_ (fun a=>(SparseFirstPass.Item.ready a).trial.answer)
  obtain ⟨_J,concrete⟩:=root_timed C
  have short:Small (fun a:SparseFirstPass.Item C=>(SparseFirstPass.Item.ready a).source.length)
      (fun a=>(BucketFile.coefficients (OwnedIsolation.rootVector a.1.host.model (SparseFirstPass.Item.prime a))).length):=
    (concrete.reindex SparseFirstPass.Item.ready).short_
  have buckets:=coefficients.post
    (bucket_return.reindex (fun a:SparseFirstPass.Item C=>(SparseFirstPass.Item.ready a).trial)) short fuel
  exact ⟨K,Paid.pre (SparseFirstPass.Item.request C) buckets fuel⟩

theorem second (C:ℕ) (T:SparseSecondPass.Input C→ℕ)
    (entries:EntryCost.TimeContract (secondInput (C:=C)) (T∘Sigma.fst)):
    ∃K,Paid (SparseSecondPass.Item.source C) (fun a=>a.1.row a.2) (secondGas K T∘Sigma.fst):=by
  obtain ⟨K,root⟩:=entries.run C 1 secondInput
    (fun a=>(SparseSecondPass.Item.pinned a).native.root)
    (fun a=>(SparseSecondPass.Item.pinned a).native.cap) (T∘Sigma.fst)
  have fuel (a:SparseSecondPass.Item C):0<secondGas K T a.1:=
    Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive K a.1.original.host.graph.s a.1.original.host.graph.delta)
  have prepared:=Paid.pre
    (Pin.prepared.reindex (fun a:SparseSecondPass.Item C=>(SparseSecondPass.Item.pinned a).pin)) root fuel
  have coefficients:=prepared.congr_ (fun a=>(SparseSecondPass.Item.pinned a).pin.answer)
  obtain ⟨_J,concrete⟩:=pinned_root C
  have short:Small (fun a:SparseSecondPass.Item C=>(SparseSecondPass.Item.pinned a).source.length)
      (fun a=>(BucketFile.coefficients (OwnedIsolation.rootVector (OwnedLocals.pin a.1.original.host.model a.2) a.1.prime)).length):=
    (concrete.reindex SparseSecondPass.Item.pinned).short_
  have buckets:=coefficients.post
    (pinned_bucket_return.reindex (fun a:SparseSecondPass.Item C=>(SparseSecondPass.Item.pinned a).pin)) short fuel
  exact ⟨K,Paid.pre (SparseSecondPass.Item.request C) buckets fuel⟩

theorem first_short (C:ℕ):Small (fun a:SparseFirstPass.Item C=>(SparseFirstPass.Item.source C a).length)
    (fun a=>(a.1.row a.2).length):=by
  obtain ⟨K,root⟩:=bucket_timed C
  exact (DensePacketRing.Timed.pre (SparseFirstPass.Item.request C) (root.reindex SparseFirstPass.Item.ready)
    (fun a=>Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive K a.1.host.graph.s a.1.host.graph.delta))).short_

theorem second_short (C:ℕ):Small (fun a:SparseSecondPass.Item C=>(SparseSecondPass.Item.source C a).length)
    (fun a=>(a.1.row a.2).length):=by
  obtain ⟨K,root⟩:=pinned_bucket C
  exact (DensePacketRing.Timed.pre (SparseSecondPass.Item.request C) (root.reindex SparseSecondPass.Item.pinned)
    (fun a=>Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive K a.1.original.host.graph.s a.1.original.host.graph.delta))).short_

end Paper7.NormalBarrier.Isolation.SparsePaidCalls
#print axioms Paper7.NormalBarrier.Isolation.SparsePaidCalls.first
#print axioms Paper7.NormalBarrier.Isolation.SparsePaidCalls.second
