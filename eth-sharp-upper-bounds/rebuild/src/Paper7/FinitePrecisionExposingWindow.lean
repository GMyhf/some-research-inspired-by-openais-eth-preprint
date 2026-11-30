import Paper7.FinitePrecisionReversePacking

/-! The reversed full source array exposes a+1 low digits at zero,
and the original parity bit at every allowed numerical probe. -/

namespace Paper7.ExposureSeats

open SourceSeats ExposedOrdinary NativeNetwork NativePackets NativeCauchy ModeLabels MeshRatio
attribute [local instance] Classical.propDecidable

variable {k r b n:ℕ} {E V R:Type} [Fintype E] [Fintype V] [CommRing R]
variable (own:E×Bool→V) (l:V→Word (k+2) r) (c:E→Word (k+2) r)
variable (slots:E×Bool ↪ Segment k r b) (good:∀e,Core (cell (seat (slots e) 0)))
  (classes:∀e,cell (seat (slots e) 0)=originalClass own l c e)
variable (T:OrdinaryMenu.Tensors own R) (pol:Units slots→Bool) (g₀:Fin r) (core:∀v,l v 0=g₀)

noncomputable abbrev back := revWires (network own T pol) (positions slots good).symm

noncomputable abbrev backPack := pack (network own T pol) (back own slots good T pol)

include classes in
theorem back_labels (z:Seat (k+2) r b) :
    (rowWords l slots good ((network own T pol).left (back own slots good T pol z)),
    colWords c slots good ((network own T pol).right (back own slots good T pol z)))=cell z :=
  (labels own l c slots good classes T pol (reverseSeat _ _ _ z)).trans (reverse_cell z)

noncomputable abbrev backGroups (d:Fin (k+2)) := owners (network own T pol) (back own slots good T pol)
  (rowWords l slots good) (colWords c slots good) (back_labels own l c slots good classes T pol) d

noncomputable def backPlan : Plan own T pol (backPack own slots good T pol)
    (backGroups own l c slots good classes T pol 0) (origin (k+2)+1) where
  core:=g₀
  carriers:=carriers slots good
  hardOwner:=core
  hardRead e s:=reverse_reads _ _ (by omega) (hard_reads slots good own T pol e s)
  pinRead u:=reverse_reads _ _ (by omega) (pin_reads slots good own T pol u)

include core in
theorem exposed_window (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^((k+2)+1)=0) (g:Fin r) :
    contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) (origin (k+2)+1) 0
      (backPack own slots good T pol) (backGroups own l c slots good classes T pol 0) (ZeroMode.empty _ 0 n) g)=
      if g=g₀ then contraction (SourceHost.subdivide own T) else 1 := by
  let ha:0<k+2:=by omega
  have ac:Active 0 (origin (k+2)+1):=⟨0,by rw [plus_node ha];norm_num⟩
  apply exposed own T pol _ _ (symbols 0) _ _ (printed 0) ac (backPlan own l c slots good classes T pol g₀ core)
  intro p i j
  rw [plus_matrix φ ha hp,plus_node ha]
  by_cases h:((backPack own slots good T pol).P.colSlot p j).val = ((backPack own slots good T pol).P.rowSlot p i).val+1
  · rw [if_pos h,if_pos (by omega)]
  · rw [if_neg h,if_neg (by omega)]

include core in
theorem exposed_successor_parity (two:(2:R)=0) (z:R) (g:Fin r) :
    contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) (origin (k+2)+1) z
      (backPack own slots good T pol) (backGroups own l c slots good classes T pol 0) (ZeroMode.empty _ 0 n) g)=
      if g=g₀ then contraction (SourceHost.subdivide own T) else 1 := by
  have ac:Active 0 (origin (k+2)+1):=⟨0,by rw [plus_node (by omega)];norm_num⟩
  apply exposed own T pol _ _ (symbols 0) _ _ (printed 0) ac (backPlan own l c slots good classes T pol g₀ core)
  exact MenuParity.entry_of_two two _ _ _

#print axioms backPlan
#print axioms exposed_window
#print axioms exposed_successor_parity

end Paper7.ExposureSeats
