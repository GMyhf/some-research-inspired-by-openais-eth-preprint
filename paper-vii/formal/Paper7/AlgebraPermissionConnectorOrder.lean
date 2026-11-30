import Paper7.AlgebraPermissionDenseCycle
import Paper7.AlgebraPermissionRepairVertices

/-! Choose a real cyclic order of blocks from their actual (distinct)
entry and exit vertices and their incident forbidden-arc degrees. -/

namespace Paper7.PermissionConnectorOrder

open Finset PermissionSecretTour PermissionPureVertices PermissionRepairVertices
open scoped Classical BigOperators

variable {V X : Type} [Fintype X] [DecidableEq X] [DecidableEq V]
  (F : Finset (Arc V)) (entry exit : X↪V)

noncomputable def bad (x:X) : Finset X := univ.filter (fun y=>
  banned F (exit x) (entry y) ∨ banned F (exit y) (entry x))

omit [DecidableEq X] [DecidableEq V] in
theorem symmetric (x y : X) : y∈bad F entry exit x ↔ x∈bad F entry exit y := by
  simp only [bad,mem_filter,mem_univ,true_and,or_comm]

theorem bound (x : X) : (bad F entry exit x).card ≤ degree F (exit x)+degree F (entry x) := by
  let out := univ.filter (fun y:X=>banned F (exit x) (entry y))
  let inc := univ.filter (fun y:X=>banned F (exit y) (entry x))
  have forward : out.card ≤ (neighbours F (exit x)).card :=
    card_le_card_of_injOn entry
      (fun _ h=>neighbours_cover _ _ _ (Or.inl (mem_filter.mp h).2)) entry.injective.injOn
  have back : inc.card ≤ (neighbours F (entry x)).card :=
    card_le_card_of_injOn exit
      (fun _ h=>neighbours_cover _ _ _ (Or.inr (mem_filter.mp h).2)) exit.injective.injOn
  have set : bad F entry exit x=out∪inc := by ext y;simp [bad,out,inc]
  rw [set]
  exact (card_union_le ..).trans (Nat.add_le_add (forward.trans (neighbours_card ..)) (back.trans (neighbours_card ..)))

theorem order (d : ℕ) (rows : ∀x,degree F (exit x)≤d) (cols : ∀x,degree F (entry x)≤d)
    (room : 8*d+1<Fintype.card X) :
    ∃ z : CycleCompletion.Spanning X, ∀ x, ¬banned F (exit x) (entry (z.val x)) := by
  have cap (x:X) : (bad F entry exit x).card≤2*d := (bound F entry exit x).trans
    ((Nat.add_le_add (rows x) (cols x)).trans_eq (by ring))
  obtain ⟨z,ok⟩ := PermissionDenseCycle.permutation (bad F entry exit) (2*d) cap (symmetric F entry exit) (by omega)
  exact ⟨z,fun x b=>ok x (mem_filter.mpr ⟨mem_univ _,Or.inl b⟩)⟩

#print axioms bound
#print axioms order

end Paper7.PermissionConnectorOrder
