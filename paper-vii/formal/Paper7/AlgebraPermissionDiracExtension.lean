import Paper7.AlgebraPermissionDiracLongest

/-! Connectivity and extension of an actual partial cycle under the
original half-population minimum-degree condition. -/
namespace Paper7.PermissionDirac
open Function Finset Equiv
open scoped Classical
variable {V : Type} [Fintype V] {R : V → V → Prop} {m : ℕ}

theorem common_neighbor (loop : Irreflexive R) (symmetric : Symmetric R)
    (degree : ∀ v, Fintype.card V ≤ 2*(neighbors (R:=R) v).card) (x y : V) :
    R x y ∨ ∃ z, R x z ∧ R y z := by
  by_cases direct : R x y
  · exact Or.inl direct
  · right
    by_contra! none
    let A := neighbors (R:=R) x
    let B := neighbors (R:=R) y
    have nox : x∉A∪B := by
      simp only [A,B,neighbors,mem_union,mem_filter,mem_univ,true_and,not_or]
      exact ⟨loop x,fun h=>direct (symmetric h)⟩
    have dis : Disjoint A B := disjoint_left.mpr (by
      intro z hx hy
      exact none z (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    have proper : A∪B ⊂ univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ _,fun eq=>nox (eq.symm ▸ mem_univ _)⟩
    have h := card_lt_card proper
    rw [card_union_of_disjoint dis,card_univ] at h
    have dx := degree x
    have dy := degree y
    change A.card+B.card < Fintype.card V at h
    change Fintype.card V ≤ 2*A.card at dx
    change Fintype.card V ≤ 2*B.card at dy
    omega

theorem crossing (positive : 0<m) (loop : Irreflexive R) (symmetric : Symmetric R)
    (degree : ∀ v, Fintype.card V ≤ 2*(neighbors (R:=R) v).card)
    (f : Fin m ↪ V) (y : V) (outside : ∀ i, f i≠y) :
    ∃ i : Fin m, ∃ z : V, (∀ j, f j≠z) ∧ R (f i) z := by
  rcases common_neighbor loop symmetric degree (f ⟨0,positive⟩) y with direct|⟨z,left,right⟩
  · exact ⟨⟨0,positive⟩,y,outside,direct⟩
  · by_cases inside : ∃ j, f j=z
    · obtain ⟨j,rfl⟩ := inside
      exact ⟨j,y,outside,symmetric right⟩
    · exact ⟨⟨0,positive⟩,z,fun j h=>inside ⟨j,h⟩,left⟩

def rotate [NeZero m] (f : Fin m ↪ V) (i : Fin m) : Fin m ↪ V :=
  (Equiv.addRight i).toEmbedding.trans f

omit [Fintype V] in
theorem rotated_cycle [NeZero m] (f : Fin m ↪ V) (i : Fin m) (cycle : Cycle R f) :
    Cycle R (rotate f i) := by
  intro j
  change R (f (j+i)) (f ((j+1)+i))
  simpa only [add_right_comm j 1 i] using cycle (j+i)

omit [Fintype V] in
theorem cycle_path [NeZero m] (f : Fin m ↪ V) (cycle : Cycle R f) : Path R f := by
  intro i hi
  have next : (⟨i,by omega⟩ : Fin m)+1=⟨i+1,hi⟩ :=
    Fin.ext (Fin.val_add_one_of_lt' hi)
  simpa only [next] using cycle ⟨i,by omega⟩

omit [Fintype V] in
theorem cycle_extend [NeZero m] (positive : 0<m) (symmetric : Symmetric R)
    (f : Fin m ↪ V) (cycle : Cycle R f) (i : Fin m) (v : V)
    (outside : ∀ j, f j≠v) (edge : R (f i) v) :
    ∃ g : Fin (m+1) ↪ V, Path R g := by
  let h := rotate f i
  have fresh : ∀ j, v≠h j := fun j eq=>outside (j+i) eq.symm
  refine ⟨push h v fresh,push_path R h v fresh
    (cycle_path h (rotated_cycle f i cycle)) ?_⟩
  intro _
  change R v (f ((⟨0,positive⟩ : Fin m)+i))
  simpa only [show (⟨0,positive⟩:Fin m)=0 from rfl,zero_add] using symmetric edge

#print axioms common_neighbor
#print axioms crossing
#print axioms rotated_cycle
#print axioms cycle_extend
end Paper7.PermissionDirac
