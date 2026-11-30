import Paper7.OrdinaryMenuDiagonalNegative
import Paper7.NormalBarrierExposedReduction

/-! Reduction of the actual working-precision returns on the original
quadratic four-slot geometry. The target of the reduction determines the
exposed window; the source ring retains its independent native precision. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal
open NativeNetwork NativePackets SourceSeats ExposureSeats ExposedOrdinary NativeCauchy
  ModeLabels MeshRatio NormalBarrier.ExposedSupport
open scoped Classical BigOperators
variable {k r q n : ℕ} {E V R S : Type} [Fintype E] [Fintype V] [CommRing R] [CommRing S]
  (own : E × Bool → V) (l : V → SourceSeats.Word (k+2) r) (c : E → SourceSeats.Word (k+2) r)
  (fit : ∀ u v, SourceFilling.adjust (SourceHost.oldLoad own l c u v) ≤ height (k+2) (baseCopies k q))
  (word : SourceSeats.Word (k+2) r) (slots : E ↪ Segment k r (2*baseCopies k q))
  (diagonal : ∀ e, cell (seat (slots e) 0) = (word,word)) (T : OrdinaryMenu.Tensors own R)
  (φ : TruncatedProbeMenu.Base →+* R) (ψ : R →+* S)
local notation "pol_" => signs own l c fit word slots diagonal
local notation "Back" => samePack own l c fit word slots diagonal T
local notation "Owners" => sameGroups own l c fit word slots diagonal T 0
local notation "P" => origin (k+2)+1

private theorem positive_active : Active 0 (origin (k+2)+1) :=
  ⟨0, by rw [plus_node (by omega)]; norm_num⟩

include φ
theorem working_child {z : R}
    (routing : ZeroMode.Routing (weights (Back).P P (ψ z)) P) (g : Fin r) :
    ψ (contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) P z
      Back Owners (ZeroMode.empty _ 0 n) g)) =
      if g=word 0 then ψ (contraction (SourceHost.subdivide own T)) else 1 := by
  rw [NativeRename.returns]
  exact map_hard_root (symbols 0) (by omega) P z φ ψ own T pol_ _ _ (printed 0)
    positive_active (backPlan own word slots diagonal T pol_) routing g

theorem working_window (hp : (2:S)^((k+2)+1)=0) (g : Fin r) :
    ψ (contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) P 0
      Back Owners (ZeroMode.empty _ 0 n) g)) =
      if g=word 0 then ψ (contraction (SourceHost.subdivide own T)) else 1 := by
  apply working_child own l c fit word slots diagonal T φ ψ _ g
  intro p i j
  rw [map_zero, plus_matrix (ψ.comp φ) (by omega) hp, plus_node (by omega)]
  by_cases hit : ((Back).P.colSlot p j).val = ((Back).P.rowSlot p i).val+1
  · rw [if_pos hit, if_pos (by omega)]
  · rw [if_neg hit, if_neg (by omega)]

theorem working_parity (two : (2:S)=0) (z : R) (g : Fin r) :
    ψ (contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) P z
      Back Owners (ZeroMode.empty _ 0 n) g)) =
      if g=word 0 then ψ (contraction (SourceHost.subdivide own T)) else 1 :=
  working_child own l c fit word slots diagonal T φ ψ (MenuParity.entry_of_two two _ _ _) g

theorem working_probe (working : (2:R)^(n+1)=0) (window : (2:S)^((k+2)+1)=0) :
    ψ (deformation (Back).P (leftValue Back) (rightValue Back) (weights (Back).P P 0)) =
      ψ (contraction (SourceHost.subdivide own T)) := by
  have ha : 0<k+2 := by omega
  rw [ZeroMode.complete (n:=n) Back Owners (symbols 0) ha P 0 φ working (printed 0)
    positive_active (fun p g i v=>crossing_zero (Owners).tiles _ (printed 0) ha P positive_active p g i v),
    map_prod]
  calc
    _ = ∏g:Fin r, if g=word 0 then ψ (contraction (SourceHost.subdivide own T)) else 1 :=
      Finset.prod_congr rfl (fun g _=>working_window (n:=n) own l c fit word slots diagonal T φ ψ window g)
    _ = _ := by classical simp

end Paper7.OrdinaryMenuDiagonal
#print axioms Paper7.OrdinaryMenuDiagonal.working_window
#print axioms Paper7.OrdinaryMenuDiagonal.working_parity
#print axioms Paper7.OrdinaryMenuDiagonal.working_probe
