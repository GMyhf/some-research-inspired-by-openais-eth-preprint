import Paper7.NativeDfsPublicWalk
import Paper7.NativeDfsOriginalMenu

/-! Every event exposed on the real stack belongs to the original
budgeted list. Conversely, all members occur during this same sweep. -/
namespace Paper7.NativeDfsBudget.Seed
open Bank Rectangle

theorem seen_at (ws:List ℕ) (p m i:ℕ) {x:List ℕ} (h:x∈issue ws ((stackStep ws)^[i] (pushRoot p m))):
    x∈entries ws p m:=by
  let T:=traffic ws p m;let root:=pushRoot p m
  have empty (t:ℕ):(stackStep ws)^[t] []=[]:=by induction t with | zero=>rfl | succ t ih=>rw [Function.iterate_succ_apply',ih];rfl
  have before:i<T:=by
    by_contra! late
    have split:i=(i-T)+T:=by omega
    have gone:(stackStep ws)^[i] root=[]:=by rw [split,Function.iterate_add_apply,ends,empty]
    change x∈issue ws ((stackStep ws)^[i] root) at h;rw [gone] at h;exact List.not_mem_nil h
  let frames:=expand ws root
  have event_:x∈event (run i frames):=by
    change x∈event (run i (expand ws root));rw [←run_slots,iter_run,←issued];exact h
  have visit:x∈events T frames:=by
    rw [show T=i+(1+(T-i-1)) by omega,events_add,events_add]
    apply List.mem_append_right;apply List.mem_append_left;exact List.mem_append_left _ event_
  have all_:events T frames=(entries ws p m):=by
    unfold frames root;rw [root_expanded];simpa [T] using (walk ws p m [] []).2
  exact all_ ▸ visit

theorem issued_candidate (C n m t:ℕ) {s:Slot} {ss:List Slot}
    (state:(stackStep (weights C n))^[t] (pushRoot n m)=s::ss) (done_:ss.length=(weights C n).length):
    (digits ss).reverse∈(entries (weights C n) n m).toFinset:=by
  apply List.mem_toFinset.mpr;apply seen_at _ n m t
  simp only [state,issue,done_,lt_self_iff_false,if_false,List.mem_singleton]
end Paper7.NativeDfsBudget.Seed
#print axioms Paper7.NativeDfsBudget.Seed.issued_candidate
