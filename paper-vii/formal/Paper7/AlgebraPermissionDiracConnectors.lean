import Paper7.AlgebraPermissionDiracForbidden
import Paper7.AlgebraPermissionConnectorOrder

/-! The original entry/exit connector graph satisfies the half-degree
condition once q-1-2d is at least q/2. -/
namespace Paper7.PermissionConnectorOrder
open Finset PermissionSecretTour PermissionPureVertices PermissionRepairVertices
open scoped Classical BigOperators
variable {V X : Type} [Fintype X] [DecidableEq X] [DecidableEq V]
  (F : Finset (Arc V)) (entry exit : X↪V)

theorem dirac_order (d : ℕ) (rows : ∀ x, degree F (exit x)≤d)
    (cols : ∀ x, degree F (entry x)≤d) (large : 3≤Fintype.card X)
    (room : 4*d+2≤Fintype.card X) :
    ∃ z : CycleCompletion.Spanning X, ∀ x, ¬banned F (exit x) (entry (z.val x)) := by
  have cap (x : X) : (bad F entry exit x).card≤2*d := (bound F entry exit x).trans
    ((Nat.add_le_add (rows x) (cols x)).trans_eq (by ring))
  obtain ⟨z,ok⟩ := PermissionDirac.forbidden (bad F entry exit) (2*d) cap
    (symmetric F entry exit) large (by omega)
  exact ⟨z,fun x h=>ok x (mem_filter.mpr ⟨mem_univ _,Or.inl h⟩)⟩

#print axioms dirac_order
end Paper7.PermissionConnectorOrder
