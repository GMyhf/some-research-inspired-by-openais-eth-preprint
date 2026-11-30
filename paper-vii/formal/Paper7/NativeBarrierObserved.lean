import Paper7.NativeBarrierShift
import Paper7.NativeBarrierTable
import Paper7.FinitePrecisionOnlyZero

/-! The whole q by q register is the actual completed source probe,
with the very same graph, slot chart and input-independent packing. -/
namespace Paper7.NativeBarrier
open NativeBarrierHost NativeBarrierSeats NativeNetwork NativePackets NativeCauchy CanonicalLift
open Filtered SourceSeats ModeLabels ZeroMode MeshRatio
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {R K:Type} [CommRing R] [Field K] {h k r b:ℕ}
variable (γ:Word (k+1) r) (copies:Ports h↪Fin b)

def sideSign (R:Type) [CommRing R] (h:ℕ) (i:Fin (q h)):R:=∏j:Fin h,if bits h i j then -1 else 1

theorem sideSign_square (i:Fin (q h)):sideSign R h i*sideSign R h i=1:=by
  rw [sideSign,←Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  cases bits h i j <;> simp

noncomputable def observed:Matrix (Fin (q h)) (Fin (q h)) R:=fun i j=>
  let F:=packing γ copies (switches h i j) (table R h)
  deformation F.P (leftValue F) (rightValue F) (weights F.P (prev (k+1)) 0)

theorem observed_matrix (φ:TruncatedProbeMenu.Base→+*R):
    observed γ copies=signed (register R h) (sideSign R h) (sideSign R h):=by
  ext i j
  change deformation _ _ _ _=signed _ _ _ i j
  rw [NativeBarrierHost.completed γ copies (switches h i j) (table R h) φ,table_register,Fintype.prod_sum_type]
  change register R h i j*(sideSign R h i*sideSign R h j)=sideSign R h i*register R h i j*sideSign R h j
  ring

theorem observed_rank {p:ℕ} (w:AlgebraCapacity.CoefficientWord R K p) (φ:TruncatedProbeMenu.Base→+*R):
    IsLeast {z|Factors (observed (R:=R) γ copies) z} (registerWidth h p):=by
  rw [observed_matrix γ copies φ]
  exact signed_rank w h _ _ (sideSign_square) (sideSign_square)

theorem minus_active:Active 0 (prev (k+1)):=by
  refine ⟨-1,?_⟩
  rw [prev_node]
  norm_num

variable (switch:Ports h→Bool) (T:(Ports h→Bool)→R)
local notation "F"=>packing γ copies switch T
local notation "O"=>groups γ copies switch T (0:Fin (k+1))
local notation "S"=>NativeBarrierSeats.symbols (b:=b) (r:=r) (0:Fin (k+1))
theorem completed_mode (φ:TruncatedProbeMenu.Base→+*R) (n:ℕ) (nil:(2:R)^(n+1)=0):
    (∏g,contraction (SelectedRecurrence.childNet S (by omega) (prev (k+1)) 0 F O (empty S 0 n) g))=
      T switch*∏i,if switch i then (-1:R) else 1:=by
  have full:=ZeroMode.complete F O S (by omega) (prev (k+1)) (0:R) φ nil
    (NativeBarrierSeats.printed 0) (minus_active (k:=k))
    (MeshRatio.crossing_zero (O).tiles S (NativeBarrierSeats.printed 0) (by omega) _ (minus_active (k:=k)))
  exact full.symm.trans (NativeBarrierHost.completed γ copies switch T φ)

theorem positive_mode (n:ℕ) (β:NativePacketSum.Pick (SelectedPacket.Modes S 0 n) (wires (F).P))
    (nonzero:β≠zeroPick F S):
    (∏g,contraction (SelectedRecurrence.childNet S (by omega) (prev (k+1)) (0:R) F O (SelectedPacket.fromPick S β) g))=0:=by
  exact ZeroMode.only_mode F O S (by omega) _ _
    (MeshRatio.crossing_zero (O).tiles S (NativeBarrierSeats.printed 0) (by omega) _ (minus_active (k:=k))) β nonzero

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrier.observed_rank
#print axioms Paper7.NativeBarrier.completed_mode
#print axioms Paper7.NativeBarrier.positive_mode
