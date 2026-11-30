import Paper7.NativeBarrierP5
import Paper7.NativeBarrierPinnedRoot

namespace Paper7.NativeBarrierP5
open NativeBarrier NativeBarrierHost NativeNetwork CanonicalLift AlgebraCapacity SourceSeats Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {R K:Type} [CommRing R] [Field K] {h k r b:ℕ}
variable (γ:Word (k+1) r) (copies:Ports h↪Fin b) (base:ℕ)

theorem zero_entry:rawTable R h 0 (fun _=>false)=1:=by
  have pos:1<2^(4*h+1):=Nat.one_lt_two_pow (by omega)
  simp [rawTable,raw,products,unaryPair,Nat.mod_eq_of_lt pos]

theorem scaled_entry (x:Ports h→Bool):rawTable R h base x=(2:R)^base*rawTable R h 0 x:=by
  simp [rawTable,raw]

theorem original_scale (switch:Ports h→Bool):
    contraction (Netw γ copies switch (rawTable R h base))=
      (2:R)^base*contraction (Netw γ copies switch (rawTable R h 0)):=by
  rw [NativeBarrierHost.original,NativeBarrierHost.original,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [scaled_entry]
  ring

theorem original_height (w:CoefficientWord R K (creation h base)) (switch:Ports h→Bool):
    (2:R)^base∣contraction (Netw γ copies switch (rawTable R h base)) ∧
      ¬(2:R)^(base+1)∣contraction (Netw γ copies switch (rawTable R h base)):=by
  rw [original_scale γ copies base switch]
  apply NativeBarrier.exact_height w base (by unfold creation;omega)
  rw [NativeBarrierHost.original_parity γ copies switch (rawTable R h 0) w.red (coefficient_two w),zero_entry,map_one]

theorem original_nonzero (w:CoefficientWord R K (creation h base)) (switch:Ports h→Bool):
    contraction (Netw γ copies switch (rawTable R h base))≠0:=by
  intro zero
  have no:¬(2:R)^(base+1)∣contraction (Netw γ copies switch (rawTable R h base)):=
    (original_height γ copies base w switch).2
  rw [zero] at no
  exact no (dvd_zero _)

end Paper7.NativeBarrierP5
#print axioms Paper7.NativeBarrierP5.original_height
#print axioms Paper7.NativeBarrierP5.original_nonzero
