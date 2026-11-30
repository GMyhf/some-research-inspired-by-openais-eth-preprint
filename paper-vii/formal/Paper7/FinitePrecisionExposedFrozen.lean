import Paper7.FinitePrecisionTwoMenus
import Paper7.FinitePrecisionMenuRecovery

/-! The exposing array is also an entire valid original frozen root
on the very same signed host. Every group has the printed M/64 capacity. -/

namespace Paper7.ExposureSeats

open NativeNetwork NativePackets NativeShadow NativeMesh SourceSeats ExposedOrdinary
  SourceHost SourceFilling ModeLabels
variable {k q u:ℕ} {S A E V:Type} [CommRing S] [CommRing A] [Fintype E] [Fintype V]
  (own:E×Bool→V) (oldL:V→Word (k+2) 64) (oldC:E→Word (k+2) 64) (T:OrdinaryMenu.Tensors own A)
  (fit:∀i j,adjust (oldLoad own oldL oldC i j)≤SourceSeats.height (k+2) (baseCopies k q))
  (slots:E×Bool ↪ Segment k 64 (2*baseCopies k q)) (good:∀e,Core (cell (seat (slots e) 0)))
  (l:V→Word (k+2) 64) (c:E→Word (k+2) 64)
  (classes:∀e,cell (seat (slots e) 0)=originalClass own l c e)

noncomputable abbrev iso := identical own oldL oldC T fit slots good
noncomputable abbrev pol := oldSigns own oldL oldC fit slots good
noncomputable abbrev physical := (back own slots good T (pol own oldL oldC fit slots good)).trans
  (iso own oldL oldC T fit slots good).edges
noncomputable abbrev globalRow := rowWords l slots good ∘ (iso own oldL oldC T fit slots good).rows.symm
noncomputable abbrev globalCol := colWords c slots good ∘ (iso own oldL oldC T fit slots good).cols.symm

include classes in
theorem physical_labels (z:Seat (k+2) 64 (2*baseCopies k q)) :
    (globalRow own oldL oldC T fit slots good l ((OrdinaryMenu.graph (h:=q) own oldL oldC T).left
      (physical own oldL oldC T fit slots good z)),globalCol own oldL oldC T fit slots good c
      ((OrdinaryMenu.graph (h:=q) own oldL oldC T).right (physical own oldL oldC T fit slots good z)))=cell z := by
  let i:=iso own oldL oldC T fit slots good
  let e:=back own slots good T (pol own oldL oldC fit slots good)
  change (rowWords l slots good (i.rows.symm ((OrdinaryMenu.graph (h:=q) own oldL oldC T).left (i.edges (e z)))),
    colWords c slots good (i.cols.symm ((OrdinaryMenu.graph (h:=q) own oldL oldC T).right (i.edges (e z)))))=_
  rw [i.left,i.right,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact back_labels own l c slots good classes T _ z

variable (hu:0<u) (ua:u≤k+2) (active:u≤wires (samePack own oldL oldC T fit slots good).P)
 (nodes:Points (k+2) u→Fin (wires (samePack own oldL oldC T fit slots good).P*(2^((k+2)+1)-1)+1)→S)
 (sep:∀t,NativeProbes.Separated (nodes t))

noncomputable def frozen : Frozen S (OrdinaryMenu.graph (h:=q) own oldL oldC T) :=
  SourceSeats.root _ (physical own oldL oldC T fit slots good) (globalRow own oldL oldC T fit slots good l)
    (globalCol own oldL oldC T fit slots good c) (physical_labels own oldL oldC T fit slots good l c classes)
    (by omega) hu ua active nodes sep

theorem frozen_layout :
    (frozen own oldL oldC T fit slots good l c classes hu ua active nodes sep).F=
      samePack own oldL oldC T fit slots good :=rfl

theorem frozen_owners (t:Points (k+2) u) :
    (frozen own oldL oldC T fit slots good l c classes hu ua active nodes sep).views t=
      sameGroups own oldL oldC T fit slots good l c classes ⟨_,t.property.2.trans_le ua⟩ :=rfl

#print axioms frozen
#print axioms frozen_layout
#print axioms frozen_owners

end Paper7.ExposureSeats
