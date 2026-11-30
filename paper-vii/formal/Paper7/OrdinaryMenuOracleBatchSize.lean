import Paper7.OrdinaryMenuOracleDispatch
import Paper7.NativeDfsFileCallback

/-! Every suspended file fits a polynomial in the current ordinary state
and the one printed batch. Each empty submitted word still consumes one
physical delimiter and one actual answer. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OraclePost
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NormalBarrier CircuitLanguages CircuitLanguages.Preparation Scratch.Map
variable {U:Type} {A:Files.Word→Bool} {T:U→ℕ} {S:U→ℕ→Files.Word} {answer:U→Bool}
variable (B:Bank A T S answer)
theorem query_count (xs:List Files.Word):xs.length≤(records xs).length:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change xs.length+1≤(record x++records xs).length
    simp only [record,List.length_append,pairs_size,List.length_singleton];omega
theorem prepared_size:∃q e,∀v:Visit T,(records (B.queries v)).length≤q*((S v.1 v.2.val).length+2)^e:=by
  obtain ⟨q,e,prepared⟩:=B.prepare.size_bound
  exact ⟨q,e,fun v=>prepared v⟩
def fileCapacity (s z:ℕ):=8*(s+z+5)
variable {B} (v:Visit T) (stateCap queryCap:ℕ)
structure Limits (v:Visit T) (stateCap queryCap:ℕ):Prop where
  current:(S v.1 v.2.val).length≤stateCap
  next_:(S v.1 (v.2.val+1)).length≤stateCap
  batch:(records (B.queries v)).length≤queryCap
namespace Partial
theorem sizes (p:Partial B) (h:Limits (B:=B) p.v stateCap queryCap):
    p.data.length+3≤fileCapacity stateCap queryCap:=by
  have total:=h.batch
  rw [p.original] at total
  have cat:records (p.used++p.todo)=records p.used++records p.todo:=by simp [records]
  rw [cat,List.length_append] at total
  have old:(TraceClock.from_ T S p.v).length=(S p.v.1 p.v.2.val).length+1:=rfl
  have span:=query_count p.used
  unfold data fileCapacity
  rw [Product.pair_size,Product.pair_size,List.length_map,old]
  have small:=h.current
  omega
theorem next_fits (h:Limits (B:=B) v stateCap queryCap):
    (next (S:=S) (answer:=answer) v).length≤fileCapacity stateCap queryCap:=by
  have lim:=h.next_
  unfold next
  split
  · simp [done_,fileCapacity];omega
  · simp [start,fileCapacity];omega
theorem fits (p:Partial B) (h:Limits (B:=B) p.v stateCap queryCap):
    p.dispatch.length≤fileCapacity stateCap queryCap:=by
  unfold dispatch
  split
  · exact next_fits p.v stateCap queryCap h
  · simpa only [waiting,List.length_cons] using sizes stateCap queryCap p h
theorem nonempty (p:Partial B):∃b tail_,p.dispatch=b::tail_:=by
  unfold dispatch next
  split
  · split
    · exact ⟨_,_,rfl⟩
    · exact ⟨_,_,rfl⟩
  · exact ⟨_,_,rfl⟩
end Partial
namespace Pending
theorem address_fits (p:Pending B) (h:Limits (B:=B) p.v stateCap queryCap):
    p.q.length≤fileCapacity stateCap queryCap:=by
  have total:=h.batch
  rw [p.original] at total
  change (List.flatMap record (p.used++p.q::p.todo)).length≤queryCap at total
  simp only [List.flatMap_append,List.flatMap_cons,List.length_append,record,pairs_size,List.length_singleton] at total
  unfold fileCapacity;omega
theorem waiting_fits (p:Pending B) (h:Limits (B:=B) p.v stateCap queryCap):
    p.prior.waiting.length≤fileCapacity stateCap queryCap:=by
  simpa only [Partial.waiting,List.length_cons] using Partial.sizes stateCap queryCap p.prior h
theorem return_fits (p:Pending B) (h:Limits (B:=B) p.v stateCap queryCap):
    p.returned.length≤fileCapacity stateCap queryCap:=by
  simpa only [returned,List.length_cons] using Partial.sizes stateCap queryCap p.prior h
end Pending
end Paper7.OrdinaryMenuPublic.OraclePost
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.prepared_size
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.Partial.sizes
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.Pending.address_fits
