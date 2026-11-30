import NativeModePickedSupport
import NativeModeInvalidZero
import NativeModeMaskSumAudit

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsActive
open Menu (Wires Slot)
open NativeSourceCount (Incidence sourceFibre supportEquiv toSourceSupport support_injective)
open scoped BigOperators

-- Wires is a definition over Fin, not a reducible typeclass alias.
local instance (a : Menu.Base) (d : Slot a → Nat) : DecidableEq (Wires a d) := by
  unfold Wires
  infer_instance

local instance (a : Menu.Base) (d : Slot a → Nat) : Fintype (Wires a d) := by
  unfold Wires
  infer_instance

noncomputable instance sourceFibreFintype (m : Mode) : Fintype (sourceFibre m) := by
  classical
  unfold sourceFibre
  infer_instance

noncomputable instance choicesFintype (m : Mode) : Fintype (Choices m) :=
  @Fintype.ofFinite _ (Finite.of_injective _ (support_injective m))

/-- The actual native graph contraction equals the finite source mode
fibre when each valid product is identified with its true support
weight. A spare rank code is rejected by the real local callback and
therefore contributes zero; it is not silently left off the machine. -/
theorem actual_native_reindex_fibre (a : Environment)
    (F : Finset (Incidence a.m.a.q)→Jet a.p (a.d+1))
    (each : ∀ w : Choices a.m,
      (∏ i : Fin (a.graph.V+a.graph.H),a.dataValue (encodedRoot a.m w) i)=
        F (toSourceSupport a.m w)) :
    (localJob a.graph a.localEval).original = ∑ S : sourceFibre a.m,F S.val := by
  classical

  let P (x : (Wires a.m.a a.m.d→Bool)) := ∀ q : Slot a.m.a,(a.m.decoded x q).isSome
  let f (x : (Wires a.m.a a.m.d→Bool)) := ∏ i : Fin (a.graph.V+a.graph.H),a.dataValue x i
  have z (x : {x : (Wires a.m.a a.m.d→Bool) // ¬P x}) : f x.val=0 := by
    have xx : ¬∀ q : Slot a.m.a,(a.m.decoded x.val q).isSome := x.property
    rw [not_forall] at xx
    obtain ⟨q,hq⟩ := xx
    apply mode_invalid_zero a x.val q
    cases he : a.m.decoded x.val q with
    | none => rfl
    | some k => simp [he] at hq
  have base : (localJob a.graph a.localEval).original = ∑ x : (Wires a.m.a a.m.d→Bool),f x := by
    rw [native_mask_value_sum]
    exact physical_mask_sum _ f
  calc
    _ = ∑ x : (Wires a.m.a a.m.d→Bool),f x := base
    _ = (∑ x : {x : (Wires a.m.a a.m.d→Bool) // P x}, f x.val)+(∑ x : {x : (Wires a.m.a a.m.d→Bool) // ¬P x},f x.val) :=
      (Fintype.sum_subtype_add_sum_subtype P f).symm
    _ = ∑ x : {x : (Wires a.m.a a.m.d→Bool) // P x}, f x.val := by simp [z]
    _ = ∑ w : Choices a.m,f (encodedRoot a.m w) := by
      symm
      apply Fintype.sum_equiv (all_legal_equiv a.m)
      intro _
      rfl
    _ = ∑ S : sourceFibre a.m,F S.val := by
      apply Fintype.sum_equiv (supportEquiv a.m)
      intro w
      exact each w

#print axioms actual_native_reindex_fibre
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
