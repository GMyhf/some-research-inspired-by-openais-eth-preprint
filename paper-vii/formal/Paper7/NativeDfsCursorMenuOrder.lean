import Paper7.NativeDfsCursorContents
/-! Decode the actual chronological yields as a typed list. Its
digit projection is exactly the pruned traversal. Consequently every
legal original address occurs exactly once, even when the iterator
has already stopped before its proved traffic upper bound. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Masked.Runtime.Cursor
open Bank NativeGraphLabels NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File

abbrev Frame.Pick (f:Frame):=Original.Screened (symbols (labels f.tag) f.d) f.d.val f.n f.m

theorem witnessed (f:Frame) (i:ℕ) (live:(Visit.mk f i).yielded=true):
    ∃p:f.Pick,NativeDfsBudget.issue f.weights (f.slots i)=[p.val.val] ∧
      f.bytes i=addressFile (labels f.tag) f.d (Original.address (symbols (labels f.tag) f.d) p.val) (f.n+1).size:=by
  obtain ⟨s,ss,state,full⟩:=(issued f i).mp live
  obtain ⟨p,card,addr⟩:=address f i s ss state full
  exact ⟨p,by rw [state,NativeDfsBudget.issue,if_neg (by omega),card],addr⟩

def select_ (f:Frame) (i:ℕ) (h:(Visit.mk f i).yielded=true):f.Pick:=Classical.choose (witnessed f i h)
def atVisit (f:Frame) (i:ℕ):List f.Pick:=if h:(Visit.mk f i).yielded=true then [select_ f i h] else []
def menu (f:Frame) (N:ℕ):List f.Pick:=(List.range N).flatMap (atVisit f)
def Frame.end_ (f:Frame):ℕ:=traffic f.weights f.n f.m

theorem addressed (f:Frame) (i:ℕ) (h:(Visit.mk f i).yielded=true):
    f.bytes i=addressFile (labels f.tag) f.d (Original.address (symbols (labels f.tag) f.d) (select_ f i h).val) (f.n+1).size:=
  (Classical.choose_spec (witnessed f i h)).2

theorem single_projection (f:Frame) (i:ℕ):
    (atVisit f i).map (fun x=>x.val.val)=NativeDfsBudget.issue f.weights (f.slots i):=by
  by_cases h:(Visit.mk f i).yielded=true
  · rw [atVisit,dif_pos h,List.map_singleton]
    exact (Classical.choose_spec (witnessed f i h)).1.symm
  · have zero:=finite_rows f i
    rw [if_neg h] at zero
    rw [atVisit,dif_neg h,List.map_nil,List.length_eq_zero_iff.mp zero]

theorem projection (f:Frame):(menu f f.end_).map (fun x=>x.val.val)=entries f.weights f.n f.m:=by
  rw [menu,List.map_flatMap]
  apply Eq.trans _ (entire f)
  apply List.flatMap_congr;intro i _;exact single_projection f i

theorem once (f:Frame): (menu f f.end_).Nodup ∧ ∀x:f.Pick,x∈menu f f.end_:=by
  have eq:=projection f
  have nd:((menu f f.end_).map (fun p=>p.val.val)).Nodup:=eq.symm ▸ no_repeats f.weights f.n f.m
  refine ⟨List.Nodup.of_map _ nd,?_⟩
  intro x
  have seen:x.val.val∈entries f.weights f.n f.m:=
    (Masked.original (symbols (labels f.tag) f.d) x.val.val f.d.val f.n f.m).mpr ⟨x,rfl⟩
  rw [←eq,List.mem_map] at seen
  obtain ⟨y,mem,same_⟩:=seen
  exact (show y=x from Subtype.ext (Subtype.ext same_)) ▸ mem

theorem post_stop (f:Frame) (j i : ℕ) (halt : f.slots j = []) (reached : j ≤ i) : f.slots i = []:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le reached
  change (stackStep f.weights)^[j+d] (pushRoot f.n f.m) = []
  rw [Nat.add_comm j d,Function.iterate_add_apply,show (stackStep f.weights)^[j] (pushRoot f.n f.m)=[] from halt]
  clear reached
  induction d with
  | zero=>rfl
  | succ d ih=>rw [Function.iterate_succ_apply',ih];rfl

theorem prefix_eq {α:Type*} (g:ℕ→List α) {j N:ℕ} (bound:j≤N) (tailEmpty : ∀ i : ℕ, j ≤ i → g i = []):
    (List.range j).flatMap g=(List.range N).flatMap g:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le bound
  rw [List.range_add,List.flatMap_append,List.flatMap_map]
  have empty:(List.range d).flatMap (fun a=>g (j+a))=[]:=
    List.flatMap_eq_nil_iff.mpr (fun i _=>tailEmpty _ (Nat.le_add_right ..))
  rw [empty,List.append_nil]

theorem first_menu (f:Frame):∃j≤f.end_,f.slots j=[] ∧ (∀i<j,f.slots i≠[]) ∧ menu f j=menu f f.end_:=by
  obtain ⟨k,le,early,done_⟩:=first_stop f.weights f.n f.m
  refine ⟨k+1,le,done_,fun i hi=>early i (Nat.le_of_lt_succ hi),?_⟩
  apply prefix_eq (atVisit f) le
  intro i hi
  have empty:=post_stop f (k+1) i done_ hi
  have no:¬(Visit.mk f i).yielded=true:=by
    intro h
    obtain ⟨_,_,live,_⟩:=(issued f i).mp h
    rw [empty] at live;contradiction
  exact dif_neg no

end Paper7.NativeDfsBudget.Masked.Runtime.Cursor
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.Cursor.once
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.Cursor.first_menu
