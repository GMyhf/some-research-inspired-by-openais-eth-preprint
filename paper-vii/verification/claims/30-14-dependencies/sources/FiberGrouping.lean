import Std

namespace Paper7.DiagonalFrontend.FiberGrouping

theorem filter_all {α : Type} (f : α→Bool) (xs : List α)
    (h : ∀x∈xs,f x=true) : xs.filter f=xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have yes:=h x List.mem_cons_self
    have rest:=ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    simp [yes,rest]

theorem filter_none {α : Type} (f : α→Bool) (xs : List α)
    (h : ∀x∈xs,f x=false) : xs.filter f=[] := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have no:=h x List.mem_cons_self
    have rest:=ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    simp [no,rest]

/-- A concatenation of blocks lists the chosen members of each fiber in
their original within-block order, not just as an unordered set. -/
theorem exact_filter {α β : Type} [DecidableEq α] (groups : List α)
    (v : α) (body : α→List β) (test : β→Bool)
    (unique : groups.Nodup) (hit : v∈groups)
    (compatible : ∀w x, x∈body w → (test x=true ↔ w=v)) :
    (groups.flatMap body).filter test=body v := by
  induction groups with
  | nil=>simp at hit
  | cons w ws ih=>
    rw [List.flatMap_cons,List.filter_append]
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp unique
    by_cases eq : w=v
    · subst w
      have one := filter_all test (body v) (fun x hx=>(compatible v x hx).mpr rfl)
      have other := filter_none test (ws.flatMap body) (by
        intro x hx
        obtain ⟨a,ha,own⟩:=List.mem_flatMap.mp hx
        apply Bool.eq_false_iff.mpr
        intro yes
        exact fresh ((compatible a x own).mp yes ▸ ha))
      rw [one,other,List.append_nil]
    · have one := filter_none test (body w) (by
        intro x h
        exact Bool.eq_false_iff.mpr (fun yes=>eq ((compatible w x h).mp yes)))
      have hv : v∈ws := (List.mem_cons.mp hit).resolve_left (Ne.symm eq)
      rw [one,ih rest hv,List.nil_append]

#print axioms exact_filter
end Paper7.DiagonalFrontend.FiberGrouping
