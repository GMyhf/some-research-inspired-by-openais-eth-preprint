import Paper7.OrdinaryMenuDiagonalRouting
import Paper7.FinitePrecisionTwoMenus
/-! Reflect the original four-slot permutation within each packet. At its
positive adjacent mesh point the one retained child returns every one
of the a+1 digits, with all filler groups equal to one. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal
open SourceSeats ExposureSeats ExposedOrdinary NativeNetwork NativePackets NativeCauchy ModeLabels MeshRatio Finset
open scoped Classical BigOperators
variable {k r b n:ℕ} {E V R:Type} [Fintype E] [Fintype V] [CommRing R]
  (own:E×Bool→V) (γ:SourceSeats.Word (k+2) r) (slots:E↪Segment k r b)
  (diagonal:∀e,cell (seat (slots e) 0)=(γ,γ))
  (T:OrdinaryMenu.Tensors own R) (pol:Units slots→Bool)
local notation "F" => positions slots (core γ slots diagonal)
local notation "G" => network own T pol
abbrev reversed:=revWires G (F).symm
abbrev reflected:=pack G (reversed own γ slots diagonal T pol)
theorem back_labels (z:Seat (k+2) r b):
    (rowWords (V:=V) γ slots diagonal ((G).left (reversed own γ slots diagonal T pol z)),colWords γ slots diagonal
      ((G).right (reversed own γ slots diagonal T pol z)))=cell z:=
  (labels own γ slots diagonal T pol (reverseSeat _ _ _ z)).trans (reverse_cell z)
abbrev backGroups (d:Fin (k+2)):=owners G (reversed own γ slots diagonal T pol)
  (rowWords γ slots diagonal) (colWords γ slots diagonal) (back_labels own γ slots diagonal T pol) d
def backPlan:Plan own T pol (reflected own γ slots diagonal T pol) (backGroups own γ slots diagonal T pol 0) (origin (k+2)+1) where
  core:=γ 0
  carriers:=carriers γ slots diagonal
  hardOwner _:=rfl
  hardRead e s:=reverse_reads _ _ (by omega) (hard own γ slots diagonal T pol e s)
  pinRead u:=reverse_reads _ _ (by omega) (pin own γ slots diagonal T pol u)
local notation "B" => reflected own γ slots diagonal T pol
local notation "O" => backGroups own γ slots diagonal T pol 0
local notation "P" => origin (k+2)+1

theorem unreflected (two:(2:R)=0) (z:R) (g:Fin r):
    contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) (prev (k+2)) z
      (packing own γ slots diagonal T pol) (groups own γ slots diagonal T pol 0) (ZeroMode.empty _ 0 n) g)=
      if g=γ 0 then contraction (SourceHost.subdivide own T) else 1:=by
  apply exposed own T pol _ _ (symbols 0) _ _ (printed 0) _ (plan own γ slots diagonal T pol)
  · exact MenuParity.entry_of_two two _ _ _
  · exact ⟨-1,by rw [prev_node];norm_num⟩

theorem window (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^((k+2)+1)=0) (g:Fin r):
    contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) P 0 B O (ZeroMode.empty _ 0 n) g)=
      if g=γ 0 then contraction (SourceHost.subdivide own T) else 1:=by
  let ha:0<k+2:=by omega
  have ac:Active 0 P:=⟨0,by rw [plus_node ha];norm_num⟩
  apply exposed own T pol B O (symbols 0) _ _ (printed 0) ac (backPlan own γ slots diagonal T pol)
  intro p i j;rw [plus_matrix φ ha hp,plus_node ha]
  by_cases h:((B).P.colSlot p j).val=((B).P.rowSlot p i).val+1
  · rw [if_pos h,if_pos (by omega)]
  · rw [if_neg h,if_neg (by omega)]

theorem parity (two:(2:R)=0) (z:R) (g:Fin r):
    contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) P z B O (ZeroMode.empty _ 0 n) g)=
      if g=γ 0 then contraction (SourceHost.subdivide own T) else 1:=by
  have ac:Active 0 P:=⟨0,by rw [plus_node (by omega)];norm_num⟩
  apply exposed own T pol B O (symbols 0) _ _ (printed 0) ac (backPlan own γ slots diagonal T pol)
  exact MenuParity.entry_of_two two _ _ _

theorem completed (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^((k+2)+1)=0):
    deformation (B).P (leftValue B) (rightValue B) (weights (B).P P 0)=contraction (SourceHost.subdivide own T):=by
  have ha:0<k+2:=by omega
  have ac:Active 0 P:=⟨0,by rw [plus_node ha];norm_num⟩
  rw [ZeroMode.complete (n:=k+2) B O (symbols 0) ha P 0 φ hp (printed 0) ac (fun p g i v=>crossing_zero (O).tiles _ (printed 0) ha P ac p g i v)]
  calc
    _=∏g:Fin r,if g=γ 0 then contraction (SourceHost.subdivide own T) else 1:=
      prod_congr rfl (fun g _=>window (n:=k+2) own γ slots diagonal T pol φ hp g)
    _=_:=by classical simp

theorem completed_parity (φ:TruncatedProbeMenu.Base→+*R) (two:(2:R)=0) (z:R):
    deformation (B).P (leftValue B) (rightValue B) (weights (B).P P z)=contraction (SourceHost.subdivide own T):=by
  have ha:0<k+2:=by omega
  have ac:Active 0 P:=⟨0,by rw [plus_node ha];norm_num⟩
  rw [ZeroMode.complete (n:=0) B O (symbols 0) ha P z φ (by simpa using two) (printed 0) ac (ZeroMode.parity_cross B O _ ha P z two (printed 0) ac)]
  calc
    _=∏g:Fin r,if g=γ 0 then contraction (SourceHost.subdivide own T) else 1:=
      prod_congr rfl (fun g _=>parity (n:=0) own γ slots diagonal T pol two z g)
    _=_:=by classical simp
end Paper7.OrdinaryMenuDiagonal
#print axioms Paper7.OrdinaryMenuDiagonal.window
#print axioms Paper7.OrdinaryMenuDiagonal.completed
