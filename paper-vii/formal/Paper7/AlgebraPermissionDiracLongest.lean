import Paper7.AlgebraPermissionDiracPaths
import Mathlib.Data.Nat.Find

/-! A longest finite simple path and the original endpoint-neighbour
condition, obtained by extending the actual indexed path. -/
namespace Paper7.PermissionDirac
open Function Finset Equiv
open scoped Classical
variable {V : Type} [Fintype V] {R : V → V → Prop}

theorem longest [Nonempty V] :
    ∃ m : ℕ, 0<m ∧ ∃ f : Fin m ↪ V, Path R f ∧
      ∀ r : ℕ, ∀ g : Fin r ↪ V, Path R g → r≤m := by
  let P (m : ℕ) := ∃ f : Fin m ↪ V, Path R f
  let a : V := Classical.arbitrary V
  let one : Fin 1 ↪ V := ⟨fun _=>a,fun _ _ _=>Subsingleton.elim _ _⟩
  have base : P 1 := ⟨one,by intro i hi;omega⟩
  have pos : 1≤Fintype.card V := Fintype.card_pos
  let m := Nat.findGreatest P (Fintype.card V)
  have mp : 1≤m := Nat.le_findGreatest pos base
  obtain ⟨f,hf⟩ := Nat.findGreatest_spec pos base
  refine ⟨m,by omega,f,hf,?_⟩
  intro r g hg
  have size : r≤Fintype.card V := by simpa using Fintype.card_le_of_embedding g
  exact Nat.le_findGreatest size ⟨g,hg⟩

omit [Fintype V] in
theorem first_inside {m : ℕ} (positive : 0<m) (symmetric : Symmetric R)
    (f : Fin m ↪ V) (path : Path R f)
    (maximal : ∀ r : ℕ, ∀ g : Fin r ↪ V, Path R g → r≤m)
    (v : V) (edge : R (f ⟨0,positive⟩) v) : ∃ i, f i=v := by
  by_contra! absent
  have fresh : ∀ i, v≠f i := fun i h=>absent i h.symm
  have larger := maximal (m+1) (push f v fresh)
    (push_path R f v fresh path (fun _=>symmetric edge))
  omega

omit [Fintype V] in
theorem last_inside {m : ℕ} (positive : 0<m) (symmetric : Symmetric R)
    (f : Fin m ↪ V) (path : Path R f)
    (maximal : ∀ r : ℕ, ∀ g : Fin r ↪ V, Path R g → r≤m)
    (v : V) (edge : R (f ⟨m-1,by omega⟩) v) : ∃ i, f i=v := by
  have rev : R (reverse f ⟨0,positive⟩) v := edge
  obtain ⟨i,hi⟩ := first_inside positive symmetric (reverse f)
    (reverse_path R symmetric f path) maximal v rev
  exact ⟨Fin.rev i,hi⟩

noncomputable def neighbors (x : V) : Finset V := univ.filter (R x)

theorem count_indices {m : ℕ} (f : Fin m ↪ V) (x : V)
    (inside : ∀ v, R x v → ∃ i, f i=v) :
    (neighbors (R:=R) x).card = Fintype.card {i : Fin m // R x (f i)} := by
  let e : {i : Fin m // R x (f i)} ≃ {v : V // R x v} := Equiv.ofBijective
    (fun i=>⟨f i.val,i.property⟩)
    ⟨fun i j h=>Subtype.ext (f.injective (congrArg Subtype.val h)),by
      intro v
      obtain ⟨i,hi⟩ := inside v.val v.property
      exact ⟨⟨i,hi.symm ▸ v.property⟩,Subtype.ext hi⟩⟩
  rw [neighbors,←Fintype.card_subtype]
  exact (Fintype.card_congr e).symm

#print axioms longest
#print axioms first_inside
#print axioms last_inside
#print axioms count_indices
end Paper7.PermissionDirac
