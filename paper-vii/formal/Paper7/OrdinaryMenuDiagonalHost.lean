import Paper7.OrdinaryMenuDiagonalWindow
import Paper7.OrdinaryMenuDiagonalSchedule
import Paper7.FinitePrecisionExposedFrozen
/-! Both packings inhabit the very same typed signed ordinary network.
The exposing directory relabels each existing unary gadget once and
fixes the original rows, columns and physical wire names. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal
open SourceSeats ExposureSeats ExposedOrdinary NativeNetwork NativePackets NativeCauchy ModeLabels MeshRatio
open scoped Classical BigOperators
variable {k r q n:ℕ} {E V R:Type} [Fintype E] [Fintype V] [CommRing R]
  (own:E×Bool→V) (oldL:V→SourceSeats.Word (k+2) r) (oldC:E→SourceSeats.Word (k+2) r)
  (fit:∀u v,SourceFilling.adjust (SourceHost.oldLoad own oldL oldC u v)≤height (k+2) (baseCopies k q))
  (γ:SourceSeats.Word (k+2) r) (slots:E↪Segment k r (2*baseCopies k q))
  (diagonal:∀e,cell (seat (slots e) 0)=(γ,γ))
private theorem count_units {I U A B:Type} [Fintype I] [Fintype U] [Fintype A] [Fintype B]
    (e:((I×Bool)⊕(U×Bool))≃((I×Bool)⊕(A×Bool))⊕(B×Bool)):Fintype.card U=Fintype.card (A⊕B):=by
  have h:=Fintype.card_congr e;simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at h
  rw [Fintype.card_sum];omega
def old_units:Units slots≃(regularUnits (q:=q) own oldL oldC⊕markerUnits k r q):=by
  let T:OrdinaryMenu.Tensors own ℤ:=fun _ _=>0
  let H:=OrdinaryMenu.baseline (h:=q) own oldL oldC T
  let hid:=MarkedSeats.wire (OrdinaryMenu.splitCopies (k+2) q (by omega)) H (OrdinaryMenu.base own oldL oldC fit)
  exact Fintype.equivOfCardEq (count_units ((positions slots (core γ slots diagonal)).trans hid))
abbrev signs:=NativeRename.transportedSign (old_units own oldL oldC fit γ slots diagonal)
  (MarkerHost.polarity (K:=MarkedSeats.blocks (k+2) r q) (a:=k+2))
variable (T:OrdinaryMenu.Tensors own R)
local notation "pol" => signs own oldL oldC fit γ slots diagonal
abbrev iso:NativeRename.Iso (network own T pol) (OrdinaryMenu.graph (h:=q) own oldL oldC T):=
  NativeRename.sameSigns (old_units own oldL oldC fit γ slots diagonal) (SourceHost.subdivide own T)
    (MarkerHost.polarity (K:=MarkedSeats.blocks (k+2) r q) (a:=k+2))
local notation "I" => iso own oldL oldC fit γ slots diagonal T
abbrev physical:=(reversed own γ slots diagonal T pol).trans (I).edges
abbrev globalRow:=rowWords γ slots diagonal ∘ (I).rows.symm
abbrev globalCol:=colWords γ slots diagonal ∘ (I).cols.symm
local notation "G" => OrdinaryMenu.graph (h:=q) own oldL oldC T
theorem labels_same (z:Seat (k+2) r (2*baseCopies k q)):
    (globalRow own oldL oldC fit γ slots diagonal T ((G).left (physical own oldL oldC fit γ slots diagonal T z)),
      globalCol own oldL oldC fit γ slots diagonal T ((G).right (physical own oldL oldC fit γ slots diagonal T z)))=cell z:=by
  let e:=reversed own γ slots diagonal T pol
  change (rowWords γ slots diagonal ((I).rows.symm ((G).left ((I).edges (e z)))),colWords γ slots diagonal ((I).cols.symm ((G).right ((I).edges (e z)))))=_
  rw [(I).left,(I).right,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact back_labels own γ slots diagonal T _ z
abbrev samePack:=NativeRename.transport I (reflected own γ slots diagonal T pol)
abbrev sameGroups (d:Fin (k+2)):=NativeRename.owners I _ (backGroups own γ slots diagonal T pol d)
local notation "B" => samePack own oldL oldC fit γ slots diagonal T
local notation "O" => sameGroups own oldL oldC fit γ slots diagonal T 0
local notation "P" => origin (k+2)+1
theorem same_child (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^((k+2)+1)=0) (g:Fin r):
    contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) P 0 B O (ZeroMode.empty _ 0 n) g)=
      if g=γ 0 then contraction (SourceHost.subdivide own T) else 1:=by
  rw [NativeRename.returns];exact window own γ slots diagonal T pol φ hp g
theorem same_parity (two:(2:R)=0) (z:R) (g:Fin r):
    contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) P z B O (ZeroMode.empty _ 0 n) g)=
      if g=γ 0 then contraction (SourceHost.subdivide own T) else 1:=by
  rw [NativeRename.returns];exact parity own γ slots diagonal T pol two z g
set_option maxHeartbeats 700000 in
theorem same_complete (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^((k+2)+1)=0):
    deformation (B).P (leftValue B) (rightValue B) (weights (B).P P 0)=contraction (SourceHost.subdivide own T):=by
  have ha:0<k+2:=by omega
  have ac:Active 0 P:=⟨0,by rw [plus_node ha];norm_num⟩
  rw [ZeroMode.complete (n:=k+2) B O (symbols 0) ha P 0 φ hp (printed 0) ac (fun p g i v=>crossing_zero (O).tiles _ (printed 0) ha P ac p g i v)]
  calc _=∏g:Fin r,if g=γ 0 then contraction (SourceHost.subdivide own T) else 1:=
         Finset.prod_congr rfl (fun g _=>same_child (n:=k+2) own oldL oldC fit γ slots diagonal T φ hp g)
       _=_:=by classical simp
end Paper7.OrdinaryMenuDiagonal
#print axioms Paper7.OrdinaryMenuDiagonal.same_child
#print axioms Paper7.OrdinaryMenuDiagonal.same_complete
