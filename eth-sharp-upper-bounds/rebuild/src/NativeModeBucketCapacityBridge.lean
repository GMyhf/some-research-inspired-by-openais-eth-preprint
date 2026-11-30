import NativeModePickedSupport

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeSourceCount
open NativeBucket.Width.Menu (Base Slot sAt leftOwner rightOwner)
open NativeBucket.Width.NativeModeMetadata (Mode)

/-- This bridge is valid before checking the proposed degree vector.
The physical bucket is built from the actual source rows and owner
coordinates; its degree only chooses how many incidences to select. -/
theorem actual_slot_incidence_capacity (a : Base) (d : Slot a → Nat) (q : Slot a) :
    (sAt a d q).b.Ngh =
      (blockSupport (fun e : Incidence a.q =>
        (leftOwner a e.val.1, rightOwner a e.val.2)) Finset.univ q).card := by
  classical
  let m : Mode := ⟨a,fun _ => 0,fun _ => Nat.zero_le _⟩
  have h : fromSourceSlots m (Finset.univ : Finset (Incidence m.a.q)) q = Finset.univ := by
    ext i
    simp [fromSourceSlots]
  have hcard := source_slot_card m Finset.univ q
  rw [h, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- The capacities are identical as a full vector, not just in their sum. -/
theorem actual_incidence_capacity_vector (a : Base) (d : Slot a → Nat) :
    (fun q => (sAt a d q).b.Ngh) =
      (fun q => (blockSupport (fun e : Incidence a.q =>
        (leftOwner a e.val.1, rightOwner a e.val.2)) Finset.univ q).card) := by
  funext q
  exact actual_slot_incidence_capacity a d q

#print axioms actual_slot_incidence_capacity
#print axioms actual_incidence_capacity_vector
end SharpETH.Compact.NativeSourceCount
