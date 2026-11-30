import Paper7.GlobalParityCloneOrders

/-! Rows of permission gates retain the two original clauses. A change
of their public enumeration preserves every assignment, every pin, and
the exact positions changed by a repaint. -/
noncomputable section
namespace Paper7.GlobalParityOrderedPermissions
open DefinitionalCNF OrdinaryPermissions
open scoped Classical
variable {I V:Type} [Fintype I]
def flatten_ (o:I≃Fin l) (f:I→CNF V):CNF V:=(List.ofFn (fun k:Fin l=>f (o.symm k))).flatten
theorem original (f:I→CNF V):flatten_ (Fintype.equivFin I) f=enumerate f:=rfl
omit [Fintype I] in
theorem blocks (o:I≃Fin l) (f:I→CNF V) (x:V→Bool):Holds (flatten_ o f) x ↔ ∀i,Holds (f i) x:=by
  constructor
  · intro h i c hc;apply h;apply List.mem_flatten.mpr
    exact ⟨_,List.mem_ofFn.mpr ⟨o i,by simp⟩,hc⟩
  · intro h c hc;obtain ⟨t,ht,hc⟩:=List.mem_flatten.mp hc
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp ht;exact h (o.symm j) c hc
def body (o:I≃Fin l) (F:CNF V) (q:I→V) (w s:I→Bool):CNF (V⊕I):=
  rename Sum.inl F++flatten_ o (fun i=>gates (q i) i (w i) (s i))
theorem source_order (F:CNF V) (q:I→V) (w s:I→Bool):body (Fintype.equivFin I) F q w s=add F q w s:=rfl
theorem pointwise (o:I≃Fin l) (F:CNF V) (q:I→V) (w s:I→Bool) (x:V⊕I→Bool):
    Holds (body o F q w s) x ↔ Holds (add F q w s) x:=by
  rw [body,add,holds_append,holds_append,blocks,forall_blocks]
omit [Fintype I] in
theorem signs (o:I≃Fin l) (F:CNF V) (q:I→V) (w s t:I→Bool):
    (body o F q w s).map (HCPermissions.recolor t)=body o F q w t:=by
  rw [body,List.map_append,HCPermissions.original_kept,body]
  simp [flatten_,List.map_flatten,List.map_ofFn,Function.comp_def,HCPermissions.gates_recolored]
#print axioms pointwise
#print axioms signs
end Paper7.GlobalParityOrderedPermissions
end
