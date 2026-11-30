import Paper7.OrdinaryMenuDiagonalProbes
import Paper7.OrdinaryMenuDiagonalFrozen

/-! Interpolate the actual prescribed samples at working precision
before projecting the zero value. At the intermediate negative node
the zero-mode child has the asserted parity for every sample. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal
open NativeNetwork NativePackets SourceSeats ExposureSeats ExposedOrdinary NativeCauchy NativeLocalDeformation
open ModeLabels MeshRatio NormalBarrier.ExposedSupport
open scoped Classical
variable {k q r n : ℕ} {V E R S : Type} [Fintype V] [Fintype E] [CommRing R] [CommRing S]
  (own : E×Bool→V) (l : V→SourceSeats.Word (k+2) r) (c : E→SourceSeats.Word (k+2) r)
  (fit : ∀u v,SourceFilling.adjust (SourceHost.oldLoad own l c u v)≤height (k+2) (baseCopies k q))
  (word : SourceSeats.Word (k+2) r) (slots : E↪Segment k r (2*baseCopies k q))
  (diagonal : ∀e,cell (seat (slots e) 0)=(word,word)) (T : OrdinaryMenu.Tensors own R)
  (φ : TruncatedProbeMenu.Base →+* R) (ψ : R →+* S)
local notation "F" => samePack own l c fit word slots diagonal T
local notation "t₁" => origin (k+2)+1
include φ in
theorem measured_list (window : (2:S)^((k+2)+1)=0)
    (points : Fin (wires (F).P*(2^((k+2)+1)-1)+1)→R) (sep : NativeProbes.Separated points) :
    ψ ((NativeProbes.interpolate points (fun j=>
      deformation (F).P (leftValue F) (rightValue F) (weights (F).P t₁ (points j)))).eval 0)
      =ψ (contraction (SourceHost.subdivide own T)) := by
  let Y:=NativeLocalDeformation.polynomial F t₁
  have data_ : (fun j=>deformation (F).P (leftValue F) (rightValue F) (weights (F).P t₁ (points j)))
      =fun j=>Y.eval (points j) := funext (fun j=>(evaluated F t₁ (points j)).symm)
  rw [data_,NativeProbes.interpolate_exact points sep Y (Nat.lt_succ_of_le (degree F t₁)),evaluated]
  exact prescribed_window (φ:=φ) (ψ:=ψ) (own:=own) (l:=l) (c:=c) (fit:=fit)
    (word:=word) (slots:=slots) (diagonal:=diagonal) (T:=T) window

local notation "Fw" => forwardPack own l c fit word slots diagonal T
local notation "Ow" => forwardGroup own l c fit word slots diagonal T 0
local notation "pol" => signs own l c fit word slots diagonal
include φ in
theorem negative_return (two : (2:S)=0) (z : R) (g : Fin r) :
    ψ (contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) (prev (k+2))
      z Fw Ow (ZeroMode.empty _ 0 n) g)) =
      if g=word 0 then ψ (contraction (SourceHost.subdivide own T)) else 1 := by
  have live : Active 0 (prev (k+2)):=⟨-1,by rw [prev_node];norm_num⟩
  rw [NativeRename.returns]
  exact map_hard_root (symbols 0) (by omega) (prev (k+2)) z φ ψ own T pol _ _ (printed 0) live
    (plan own word slots diagonal T pol) (MenuParity.entry_of_two two _ _ _) g

end Paper7.OrdinaryMenuDiagonal
#print axioms Paper7.OrdinaryMenuDiagonal.measured_list
#print axioms Paper7.OrdinaryMenuDiagonal.negative_return
