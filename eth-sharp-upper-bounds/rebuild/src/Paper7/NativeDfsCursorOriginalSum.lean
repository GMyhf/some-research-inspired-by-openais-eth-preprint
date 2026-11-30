import Paper7.NativeDfsCursorMenuOrder
/-! The arithmetic sum in emitted cursor order is the sum over the
original paper's typed mode addresses. The stopped suffix contributes
no additions. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Masked.Runtime.Cursor
open Bank NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File
open scoped BigOperators

theorem sum_full {R α:Type} [Fintype α] [AddCommMonoid R] (xs:List α)
    (nd:xs.Nodup) (covers:∀a:α,a∈xs) (v:α→R):(xs.map v).sum=∑i,v i:=by
  classical
  have all_:xs.toFinset=Finset.univ:=Finset.ext (fun i=>by rw [List.mem_toFinset];exact iff_of_true (covers i) (Finset.mem_univ i))
  rw [←List.sum_toFinset v nd,all_]

theorem original_sum {R:Type} [AddCommMonoid R] (f:Frame) (v:f.Pick→R):
    let s:=symbols (labels f.tag) f.d
    ∃j≤f.end_,f.slots j=[] ∧ (∀i<j,f.slots i≠[]) ∧
      ((menu f j).map v).sum=∑a:NativeModeCount.PrintedMenu s f.d.val f.n f.m,v (Original.write s a):=by
  classical
  obtain ⟨j,bound,stopped,first_,order⟩:=first_menu f
  refine ⟨j,bound,stopped,first_,?_⟩
  rw [order]
  let s:=symbols (labels f.tag) f.d
  let eqv:=Original.equivalence s f.d.val f.n f.m
  letI:Fintype f.Pick:=Fintype.ofEquiv _ eqv
  have total:=sum_full (menu f f.end_) (once f).1 (once f).2 v
  exact total.trans (eqv.sum_comp v).symm

theorem next_menu (f:Frame) (i:ℕ):menu f (i+1)=menu f i++atVisit f i:=by
  rw [menu,List.range_succ,List.flatMap_append,List.flatMap_singleton];rfl

end Paper7.NativeDfsBudget.Masked.Runtime.Cursor
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.Cursor.original_sum
