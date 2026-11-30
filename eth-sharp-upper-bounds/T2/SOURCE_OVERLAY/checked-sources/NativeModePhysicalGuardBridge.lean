import T2ModeMachineDenoted
import NativeModeBucketCapacityBridge
import NativeModePackedOrderSeal

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files
open NativeBucket.Width.Menu (Base Slot sAt leftOwner rightOwner)
open NativeBucket.Width.NativeModeMetadata (Mode)
open NativeSourceCount (Incidence actual_slot_incidence_capacity)

def physicalSlotOf (a : Base) (e : Incidence a.q) : Slot a :=
  (leftOwner a e.val.1, rightOwner a e.val.2)

theorem denoted_mode_read (u : DenotedMode) :
    u.deg = readMode (physicalMode u.buffer.val) := by
  funext q
  exact reads_physical_mode ⟨u.buffer.val,q.1,q.2⟩

theorem denoted_incidence_capacity (u : DenotedMode) :
    u.incidences = modeOf (physicalSlotOf u.base) Finset.univ := by
  funext q
  exact actual_slot_incidence_capacity u.base u.deg q

theorem denoted_mode_exact_guard (u : DenotedMode) :
    legal u.incidences u.buffer.val.K u.deg ↔
      legal (modeOf (physicalSlotOf u.base) Finset.univ) u.buffer.val.K
        (readMode (physicalMode u.buffer.val)) := by
  rw [denoted_incidence_capacity,denoted_mode_read]

def DenotedMode.nativeMode (u : DenotedMode)
    (h : legal u.incidences u.buffer.val.K u.deg) : Mode :=
  ⟨u.base,u.deg,h.1⟩

theorem denoted_native_mode_source (u : DenotedMode)
    (h : legal u.incidences u.buffer.val.K u.deg) :
    u.compactSource =
      (NativeBucket.Width.RawMenu.modeJob ⟨(u.nativeMode h).a,(u.nativeMode h).d⟩).src :=
  rfl

/-- This is the output of the actual ordinary scanner, not a new side
condition on the consumer of its framed word. -/
theorem computes_source_incidence_guard :
    Computes DenotedMode.file (fun u => [decide
      (legal (modeOf (physicalSlotOf u.base) Finset.univ) u.buffer.val.K
        (readMode (physicalMode u.buffer.val)))]) := by
  apply measured_actual_mode_guard.congr
  intro u
  simp only [denoted_mode_exact_guard]

#print axioms computes_source_incidence_guard

#print axioms denoted_mode_read
#print axioms denoted_incidence_capacity
#print axioms denoted_mode_exact_guard
#print axioms denoted_native_mode_source
end SharpETH.Compact.ModeTraversal
