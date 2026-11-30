import Paper7.AlgebraPermissionDiracOriginal

/-! The original half-degree theorem in forbidden-neighbour form. -/
namespace Paper7.PermissionDirac
open Function Finset Equiv
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

theorem forbidden (bad : V → Finset V) (d : ℕ) (bound : ∀ x, (bad x).card≤d)
    (symmetric : ∀ x y, y∈bad x ↔ x∈bad y)
    (large : 3≤Fintype.card V) (space : 2*d+2≤Fintype.card V) :
    ∃ p : CycleCompletion.Spanning V, ∀ x, p.val x∉bad x := by
  let R := fun x y : V => x≠y ∧ y∉bad x
  have loop : Irreflexive R := fun x h=>h.1 rfl
  have symm : Symmetric R := fun x y h=>⟨Ne.symm h.1,fun hy=>h.2 ((symmetric x y).mpr hy)⟩
  have degree (x : V) : Fintype.card V ≤ 2*(neighbors (R:=R) x).card := by
    have eq : neighbors (R:=R) x=({x}∪bad x)ᶜ := by
      ext y
      simp [neighbors,R,ne_comm]
    have card := card_compl ({x}∪bad x)
    have small := card_union_le ({x}:Finset V) (bad x)
    rw [card_singleton] at small
    have cap := bound x
    have pop := card_le_univ ({x}∪bad x)
    rw [eq,card]
    omega
  obtain ⟨p,h⟩ := permutation large loop symm degree
  exact ⟨p,fun x=>(h x).2⟩

#print axioms forbidden
end Paper7.PermissionDirac
