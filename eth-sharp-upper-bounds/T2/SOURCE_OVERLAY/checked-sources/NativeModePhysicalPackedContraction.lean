import NativeModeChargedSourceFibre
import NativeModePackedExactFibre
import NativeModePhysicalGuardBridge

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsActive NativeDfsControl.Files PermissionCoordinateInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeBucket.Width.NativeModeMetadata NativeSourceCount
open T2ModeMachine (frozen_five_source)
open scoped BigOperators Classical

/-- The original mode shape, with the precision used by the count fold.
The values s and delta do not appear on the request tape. -/
def DenotedMode.countEnvironment (u : DenotedMode)
    (h : legal u.incidences u.buffer.val.K u.deg) (s delta d : Nat) : Environment :=
  ⟨u.nativeMode h,s,delta,d+1,d⟩

theorem exact_count_environment_input (u : DenotedMode)
    (h : legal u.incidences u.buffer.val.K u.deg) (s delta d : Nat) :
    (u.countEnvironment h s delta d).five_source =
      pair (pair (tally (d+1)) (tally (d+1))) u.compactSource := by
  exact frozen_five_source (u.countEnvironment h s delta d)

def physicalPackedWeight (u : DenotedMode) (d : Nat) (S : Finset (Incidence u.q)) :
    Jet (d+1) (d+1) :=
  MainDifferences.diff S (fun T => MvPolynomial.eval (MainDifferences.point T)
    (paritySystem (w:=d+1) (liftRow u.q) d)) *
    (2 : Jet (d+1) (d+1)) ^ (u.q.n - (S.image variableEnd).card)

/-- After checking the actual packed guard, the true contraction's exact
source filter is precisely that mode's contribution to the full fold. -/
theorem packed_mode_exact_contraction (u : DenotedMode)
    (h : legal u.incidences u.buffer.val.K u.deg) (s delta d : Nat) :
    let a := u.countEnvironment h s delta d
    (localJob a.graph a.localEval).original =
      ∑ S ∈ (eligible u.buffer.val.K : Finset (Finset (Incidence u.q))).filter
          (fun S => codeOf (physicalSlotOf u.base) u.buffer.val.K S = physicalMode u.buffer.val),
        physicalPackedWeight u d S := by
  dsimp only
  let a := u.countEnvironment h s delta d
  have physical := actual_original_source_filter a
  change (localJob a.graph a.localEval).original =
    (∑ S ∈ (Finset.univ : Finset (Finset (Incidence u.q))).filter
        (fun S => modeOf (physicalSlotOf u.base) S = u.deg), physicalPackedWeight u d S)
    at physical
  rw [denoted_mode_read u] at physical
  exact physical.trans (packed_legal_fibre_exact (physicalSlotOf u.base) u.buffer.val.K
    (physicalMode u.buffer.val) ((denoted_mode_exact_guard u).mp h) (physicalPackedWeight u d)).symm

#print axioms exact_count_environment_input
#print axioms packed_mode_exact_contraction
end SharpETH.Compact.ModeTraversal
