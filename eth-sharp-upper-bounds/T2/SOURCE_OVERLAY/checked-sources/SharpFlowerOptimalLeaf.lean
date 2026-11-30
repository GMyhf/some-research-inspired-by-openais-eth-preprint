import SharpFlowerOptimalTree
import CPThinSchedule

namespace ETHSharpOuter.SparseDfs
open Paper7.MainSparse

theorem optimal_parameter_eq (k n : ℕ) :
    optimalParameter k n = ETHSharpOuter.sourceParameter k n := rfl

variable {V : Type} [DecidableEq V]

theorem OptimalTree.terminal {M : ℕ} {F G : Form V} {T : Paper7.MainSparse.Tree V}
    (p : OptimalTree M F T) (mem : G ∈ T.leaves) : ∀ c H, ¬violation G M c H := by
  induction p with
  | leaf F stop =>
    have eq : G=F := by simpa [Paper7.MainSparse.Tree.leaves] using mem
    simpa only [eq] using stop
  | fork _ _ _ ihl ihr =>
    rcases List.mem_append.mp mem with h|h
    · exact ihl h
    · exact ihr h

theorem OptimalTree.width_leaves {M k : ℕ} {F G : Form V} {T : Paper7.MainSparse.Tree V}
    (p : OptimalTree M F T) (m : 0<M) (wide : widthAtMost F k) (mem : G ∈ T.leaves) :
    widthAtMost G k := by
  induction p with
  | leaf F _ =>
    have eq : G=F := by simpa [Paper7.MainSparse.Tree.leaves] using mem
    simpa only [eq] using wide
  | @fork F q l r ok left right ihl ihr =>
    rcases List.mem_append.mp mem with h|h
    · exact ihl (width_child wide m ok false) h
    · exact ihr (width_child wide m ok true) h

theorem OptimalTree.leaf_occurrence {M k : ℕ} {F G : Form V} {T : Paper7.MainSparse.Tree V}
    (p : OptimalTree M F T) (m : 2≤M) (k0 : 0<k) (wide : widthAtMost F k)
    (mem : G ∈ T.leaves) (v : V) :
    occurrence G (v,false)+occurrence G (v,true) ≤ 4*M^(k-1) := by
  have stop : pick G M=none := by
    cases eq : pick G M with
    | none => rfl
    | some q =>
      exact False.elim (p.terminal mem q.1 q.2 (pick_optimal G (by omega) q eq).valid)
  exact leaf_variable G k M m k0 (p.width_leaves (by omega) wide mem) stop v

theorem vacant_terminal (M : ℕ) (m : 0<M) (F : Form V) (anti : antichain F)
    (vacant : F=∅ ∨ (∅ : Cl V)∈F) : ∀ c H, ¬violation F M c H := by
  intro c H bad
  obtain ⟨Y,hY⟩ := selected_witness (p:=(c,H)) m bad
  obtain ⟨present,_,below⟩ := Finset.mem_filter.mp hY
  rcases vacant with zero|has
  · simp [zero] at present
  · have eq : Y=(∅:Cl V) := by
      have cmp : (∅:Cl V)⊆Y := Finset.empty_subset _
      exact (anti ∅ has Y present cmp).symm
    apply bad.1.ne_empty
    exact Finset.subset_empty.mp (eq ▸ below)

#print axioms vacant_terminal
#print axioms optimal_parameter_eq
#print axioms OptimalTree.leaf_occurrence
end ETHSharpOuter.SparseDfs




