import Paper7.AlgebraPermissionFourCompatible
import Paper7.AlgebraPermissionRepairedInputs

/-! Exact live-owner and immutable original-CNF semantics of any genuine
four-switch ring, including every allowed path-arc choice. -/
namespace Paper7.PermissionFourInputs
open Finset HCSwitch CopyCuts
open scoped Classical BigOperators
variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
  (T : HCSwitch.Blocks I V) (pick : I → Bool → Fin 3)

omit [DecidableEq I] in
theorem live (signal : I → Bool → Bool) (i : I) (b : Bool) :
    enabled T pick signal (directed T i (b,pick i b)).1 (directed T i (b,pick i b)).2 ↔ signal i b=true := by
  have use := (uses T (fun _ : I => b) i b (pick i b)).mpr rfl
  have path := (supports T (route T (fun _ => b))).mpr (route_shape T (fun _ => b))
    (directed T i (b,pick i b)).1
  rw [use] at path
  constructor
  · intro h
    exact h.2 i b rfl
  · intro bit
    refine ⟨path,?_⟩
    intro j h eq
    have same := distinct T eq
    have ij : i=j := same.1
    have bh : b=h := congrArg Prod.fst same.2
    subst j
    subst h
    exact bit

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
theorem frozen (signal : I → Bool → Bool) (u w : V)
    (outside : ∀ i b, (u,w) ≠ directed T i (b,pick i b)) :
    enabled T pick signal u w ↔ edge T u w :=
  ⟨And.left,fun h => ⟨h,fun i b eq => (outside i b eq).elim⟩⟩

theorem physical {N K : ℕ} (T : HCSwitch.Blocks I (Fin N)) (pick : I → Bool → Fin 3)
    (root : Fin N) (nofix : ∀ u, T.tour u ≠ u) (signal : I → Bool → Bool) (raw : Port N K → Bool)
    (values : ∀ e : Edge N, (∀ j, raw (e,j)=true) ↔ enabled T pick signal e.val.1 e.val.2) :
    countCNF root raw = ∏ i, ((signal i false).toNat+(signal i true).toNat) := by
  let G := loopless N
  let P := enabled T pick signal
  have fits (u w : Fin N) (h : P u w) : G u w=true := edge_loopless T nofix h.1
  let base := (HCPermissions.model_fixed G root (fun _ => true) (fun e j => raw (e,j))).trans
    (HCPermissions.availability G root (fun e j => raw (e,j)))
  let legal := HCSwitch.filtered G P fits
  have reduce (z : HamiltonianWitness.CycleSet (PermanentEncoding.src G) (PermanentEncoding.dst G)) :
      (∀ e, z.val.val e=true → ∀ j, raw (e,j)=true) ↔
      (∀ e, z.val.val e=true → decide (P e.val.1 e.val.2)=true) := by
    simp only [decide_eq_true_eq]
    exact forall_congr' (fun e => forall_congr' (fun _ => values e))
  unfold countCNF
  rw [Fintype.card_congr (base.trans ((Equiv.subtypeEquivRight reduce).trans
    (legal.trans (pathChoices T pick signal).symm))),Fintype.card_pi]
  exact prod_congr rfl (fun _ _ => local_choices _)

#print axioms live
#print axioms frozen
#print axioms physical
end Paper7.PermissionFourInputs
