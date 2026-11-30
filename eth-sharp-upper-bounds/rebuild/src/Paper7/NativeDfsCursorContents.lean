import Paper7.NativeDfsCursorStepFile
/-! In the exact time order of the saved-state iterator, the issued
digit lists are the original legal addresses once each. Empty and
unproductive prefixes produce no address. -/
namespace Paper7.NativeDfsBudget.Masked.Runtime.Cursor
open Bank Hardware NativeGraphLabels NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File

theorem trace (ws:List ℕ) (ss:List Slot) (n:ℕ):
    (List.range n).flatMap (fun i=>NativeDfsBudget.issue ws ((stackStep ws)^[i] ss))=events n (expand ws ss):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,events_add]
    change _=events n (expand ws ss)++(NativeDfsBudget.event (run n (expand ws ss))++[])
    rw [List.append_nil,←run_slots,Bank.iter_run,NativeDfsBudget.issued]

theorem entire (f:Frame):
    (List.range (traffic f.weights f.n f.m)).flatMap (fun i=>NativeDfsBudget.issue f.weights (f.slots i))=entries f.weights f.n f.m:=by
  rw [show (List.range (traffic f.weights f.n f.m)).flatMap (fun i=>NativeDfsBudget.issue f.weights (f.slots i))=
    events (traffic f.weights f.n f.m) (expand f.weights (pushRoot f.n f.m)) from trace ..,root_expanded]
  simpa using (walk f.weights f.n f.m [] []).2

theorem finite_rows (f:Frame) (i:ℕ): (NativeDfsBudget.issue f.weights (f.slots i)).length=
    if (Visit.mk f i).yielded then 1 else 0:=by
  have fit:=(iter_fits (root_ok f.tag f.d f.n f.m) i).2.2.1
  change (f.slots i).length≤f.weights.length+1 at fit
  let flag:=(Visit.mk f i).yielded
  have report:flag=true↔∃s ss,f.slots i=s::ss ∧ ss.length=f.weights.length:=issued f i
  cases eq:f.slots i with
  | nil=>
    have off:flag=false:=Bool.eq_false_iff.mpr (fun h=>by obtain ⟨s,ss,hit,_⟩:=report.mp h;rw [eq] at hit;contradiction)
    change 0=(if flag then 1 else 0);rw [off];rfl
  | cons s ss=>
    rw [eq,List.length_cons] at fit
    by_cases end_:ss.length=f.weights.length
    · have yes:flag=true:=report.mpr ⟨s,ss,eq,end_⟩
      change (if ss.length<f.weights.length then [] else [(digits ss).reverse]).length=(if flag then 1 else 0)
      rw [if_neg (by omega),yes];rfl
    · have off:flag=false:=Bool.eq_false_iff.mpr (fun h=>by obtain ⟨r,t,hit,last⟩:=report.mp h;rw [eq] at hit;obtain ⟨_,rfl⟩:=List.cons.inj hit;exact end_ last)
      change (if ss.length<f.weights.length then [] else [(digits ss).reverse]).length=(if flag then 1 else 0)
      rw [if_pos (by omega),off];rfl
end Paper7.NativeDfsBudget.Masked.Runtime.Cursor
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.Cursor.entire
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.Cursor.finite_rows
