import Paper7.OrdinaryMenuDiagonalOriginal
/-! The unreflected intermediate negative shift on those very same literal
source tables, for every probe. No sign or wire is changed in the transport. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal
open NativePackets NativeNetwork SourceSeats ExposureSeats ExposedOrdinary NativeCauchy MeshRatio ModeLabels
variable {k r q n:ℕ} {E V R:Type} [Fintype E] [Fintype V] [CommRing R]
  (own:E×Bool→V) (oldL:V→SourceSeats.Word (k+2) r) (oldC:E→SourceSeats.Word (k+2) r)
  (fit:∀u v,SourceFilling.adjust (SourceHost.oldLoad own oldL oldC u v)≤height (k+2) (baseCopies k q))
  (γ:SourceSeats.Word (k+2) r) (slots:E↪Segment k r (2*baseCopies k q))
  (diagonal:∀e,cell (seat (slots e) 0)=(γ,γ)) (T:OrdinaryMenu.Tensors own R)
local notation "I" => iso own oldL oldC fit γ slots diagonal T
local notation "pol" => signs own oldL oldC fit γ slots diagonal
abbrev forwardPack:=NativeRename.transport I (packing own γ slots diagonal T pol)
abbrev forwardGroup (d:Fin (k+2)):=NativeRename.owners I _ (groups own γ slots diagonal T pol d)
local notation "F" => forwardPack own oldL oldC fit γ slots diagonal T
local notation "O" => forwardGroup own oldL oldC fit γ slots diagonal T 0
theorem same_negative (two:(2:R)=0) (z:R) (g:Fin r):
    contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) (prev (k+2)) z F O
      (ZeroMode.empty _ 0 n) g)=if g=γ 0 then contraction (SourceHost.subdivide own T) else 1:=by
  rw [NativeRename.returns];exact unreflected own γ slots diagonal T pol two z g

local notation "Back" => samePack own oldL oldC fit γ slots diagonal T
local notation "BackO" => sameGroups own oldL oldC fit γ slots diagonal T 0
local notation "P" => origin (k+2)+1
open scoped BigOperators
set_option maxHeartbeats 500000 in
theorem identical_parity (φ:TruncatedProbeMenu.Base→+*R) (two:(2:R)=0) (z:R):
    deformation (Back).P (leftValue Back) (rightValue Back) (weights (Back).P P z)=contraction (SourceHost.subdivide own T):=by
  have ha:0<k+2:=by omega
  have ac:Active 0 P:=⟨0,by rw [plus_node ha];norm_num⟩
  rw [ZeroMode.complete (n:=0) Back BackO (symbols 0) ha P z φ (by simpa using two) (printed 0) ac
    (ZeroMode.parity_cross Back BackO _ ha P z two (printed 0) ac)]
  calc _=∏g:Fin r,if g=γ 0 then contraction (SourceHost.subdivide own T) else 1:=
         Finset.prod_congr rfl (fun g _=>same_parity (n:=0) own oldL oldC fit γ slots diagonal T two z g)
       _=_:=by classical simp
set_option maxHeartbeats 500000 in
theorem negative_complete (φ:TruncatedProbeMenu.Base→+*R) (two:(2:R)=0) (z:R):
    deformation (F).P (leftValue F) (rightValue F) (weights (F).P (prev (k+2)) z)=contraction (SourceHost.subdivide own T):=by
  have ha:0<k+2:=by omega
  have ac:Active 0 (prev (k+2)):=⟨-1,by rw [prev_node];norm_num⟩
  rw [ZeroMode.complete (n:=0) F O (symbols 0) ha (prev (k+2)) z φ (by simpa using two) (printed 0) ac
    (ZeroMode.parity_cross F O _ ha (prev (k+2)) z two (printed 0) ac)]
  calc _=∏g:Fin r,if g=γ 0 then contraction (SourceHost.subdivide own T) else 1:=
         Finset.prod_congr rfl (fun g _=>same_negative (n:=0) own oldL oldC fit γ slots diagonal T two z g)
       _=_:=by classical simp
end Paper7.OrdinaryMenuDiagonal
#print axioms Paper7.OrdinaryMenuDiagonal.same_negative
#print axioms Paper7.OrdinaryMenuDiagonal.identical_parity
#print axioms Paper7.OrdinaryMenuDiagonal.negative_complete
