import Paper7.AlgebraPermissionPlantedOrder
import Paper7.AlgebraPermissionCoreTrailer

/-! Relabel the abstract planted order by the actual physical vertices
of the pure arena, with disjoint entry, exit, core and trailer. -/
namespace Paper7.PermissionPlantedLabels
open Finset PermissionPlantedOrder PermissionCoreTrailer
open scoped Classical

variable {X V:Type} [DecidableEq V] [Fintype X] (R:Finset V) (a d:R) (f:X↪V)
  (inside:∀x,f x∈R) (off:∀x,f x≠a.val ∧ f x≠d.val)

abbrev U:=rest R a.val d.val f

def label : Node X (U R a d f)→R
  | .inl false=>a
  | .inl true=>d
  | .inr (.inl x)=>⟨f x,inside x⟩
  | .inr (.inr j)=>⟨j.val,(mem_sdiff.mp j.property).1⟩

theorem disjoint_ (j:U R a d f):j.val≠a.val ∧ j.val≠d.val ∧ ∀x,j.val≠f x:=by
  have no:=(mem_sdiff.mp j.property).2
  refine ⟨fun eq=>no (mem_union_left _ (eq ▸ mem_insert_self ..)),fun eq=>no (mem_union_left _ (eq ▸ mem_insert_of_mem (mem_singleton_self _))),?_⟩
  intro x eq;exact no (mem_union_right _ (mem_map.mpr ⟨x,mem_univ x,eq.symm⟩))

include off in
theorem unique (ad:a≠d) : Function.Injective (label R a d f inside):=by
  rintro (b|(x|j)) (c|(z|i)) eq
  · cases b <;> cases c <;> first | rfl | exact (ad eq).elim | exact (ad eq.symm).elim
  · cases b
    · exact ((off z).1 (congrArg Subtype.val eq.symm)).elim
    · exact ((off z).2 (congrArg Subtype.val eq.symm)).elim
  · cases b
    · exact ((disjoint_ R a d f i).1 (congrArg Subtype.val eq.symm)).elim
    · exact ((disjoint_ R a d f i).2.1 (congrArg Subtype.val eq.symm)).elim
  · cases c
    · exact ((off x).1 (congrArg Subtype.val eq)).elim
    · exact ((off x).2 (congrArg Subtype.val eq)).elim
  · exact congrArg core (f.injective (congrArg Subtype.val eq))
  · exact ((disjoint_ R a d f i).2.2 x (congrArg Subtype.val eq.symm)).elim
  · cases c
    · exact ((disjoint_ R a d f j).1 (congrArg Subtype.val eq)).elim
    · exact ((disjoint_ R a d f j).2.1 (congrArg Subtype.val eq)).elim
  · exact ((disjoint_ R a d f j).2.2 z (congrArg Subtype.val eq)).elim
  · exact congrArg trail (show j=i from Subtype.ext (congrArg (fun u:R=>u.val) eq))

theorem all : Function.Surjective (label R a d f inside):=by
  intro v
  by_cases A:v=a
  · exact ⟨entry,A.symm⟩
  by_cases D:v=d
  · exact ⟨exit,D.symm⟩
  by_cases hit:v.val∈univ.map f
  · obtain ⟨x,_,eq⟩:=mem_map.mp hit
    exact ⟨core x,Subtype.ext eq⟩
  · have j:v.val∈U R a d f:=mem_sdiff.mpr ⟨v.property,fun h=>by
      rcases mem_union.mp h with test|q
      · rcases mem_insert.mp test with q|q
        · exact A (Subtype.ext q)
        · exact D (Subtype.ext (mem_singleton.mp q))
      · exact hit q⟩
    exact ⟨trail ⟨v.val,j⟩,rfl⟩

noncomputable def equiv (ad:a≠d) : Node X (U R a d f)≃R :=
  Equiv.ofBijective (label R a d f inside) ⟨unique R a d f inside off ad,all R a d f inside⟩

#print axioms equiv
end Paper7.PermissionPlantedLabels
