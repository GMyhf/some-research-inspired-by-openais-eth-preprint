import Paper7.NativeBarrierProbeValue
import Paper7.NativeBarrierCarryOutput

/-! The same physical input at every probe is evaluated by the printed
forward carry recurrence, including above its creation precision. -/
namespace Paper7.NativeBarrier
open NativeBarrierHost NativeBarrierSeats NativeNetwork NativePackets NativeBarrierCarry
variable {R:Type} [CommRing R] {h k r b:ℕ}
variable (γ:SourceSeats.Word (k+1) r) (copies:Ports h↪Fin b) (switch:Ports h→Bool)
local notation "F"=>packing γ copies switch (table R h)
noncomputable def probePairs (K:MatrixEntry (F).P R) (i:Fin h) (xy:Bool×Bool):R:=
  omegaWeight γ copies switch (table R h) K (.inl i) xy.1*
    omegaWeight γ copies switch (table R h) K (.inr i) xy.2

theorem complete_carry (K:MatrixEntry (F).P R):
    deformation (F).P (leftValue F) (rightValue F) K=
      output (CanonicalLift.a h:R) (run h (probePairs γ copies switch K)):=by
  rw [all_probes]
  refine Eq.trans ?_ (weighted_table h (omegaWeight γ copies switch (table R h) K))
  apply Finset.sum_congr
  · ext x; simp
  · intro x _; rfl

theorem every_probe (t:FinitePrecision.Word (k+2)) (ζ:R):
    deformation (F).P (leftValue F) (rightValue F) (NativePackets.weights (F).P t ζ)=
      output (CanonicalLift.a h:R)
        (run h (probePairs γ copies switch (NativePackets.weights (F).P t ζ))):=
  complete_carry γ copies switch _

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrier.complete_carry
#print axioms Paper7.NativeBarrier.every_probe
