import Paper7.FinitePrecisionSameSigns
import Paper7.FinitePrecisionExposingCapacity

/-! The hiding and exposing layouts are packings on literally one
already-constructed ordinary subdivision, including every fixed sign. -/

namespace Paper7.ExposureSeats

open NativeNetwork NativePackets NativeCauchy ModeLabels SourceSeats ExposedOrdinary
attribute [local instance] Classical.propDecidable

variable {k r q n:ℕ} {E V R:Type} [Fintype E] [Fintype V] [CommRing R]
  (own:E×Bool→V) (oldL:V→Word (k+2) r) (oldC:E→Word (k+2) r)
  (T:OrdinaryMenu.Tensors own R)

abbrev baseCopies (k q:ℕ):=OrdinaryMenu.baselineQuarter (k+2) q
abbrev regularUnits := SourceHost.Added own oldL oldC (SourceSeats.height (k+2) (baseCopies k q))
abbrev markerUnits (k r q:ℕ):=MarkerHost.Units (MarkedSeats.blocks (k+2) r q) (k+2)

variable (fit:∀u v,SourceFilling.adjust (SourceHost.oldLoad own oldL oldC u v)≤SourceSeats.height (k+2) (baseCopies k q))
  (slots:E×Bool ↪ Segment k r (2*baseCopies k q)) (good:∀e,Core (cell (seat (slots e) 0)))

private theorem aux_card {E U A B:Type} [Fintype E] [Fintype U] [Fintype A] [Fintype B]
    (e:((E×Bool)⊕(U×Bool)) ≃ ((E×Bool)⊕(A×Bool))⊕(B×Bool)) : Fintype.card U=Fintype.card (A⊕B) := by
  have h:=Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at h
  rw [Fintype.card_sum];omega

/-- Match every auxiliary incidence to an original unary component
of the hiding host. The bijection does not read the original tensors. -/
noncomputable def oldUnits (room:∀u v,SourceFilling.adjust (SourceHost.oldLoad own oldL oldC u v)≤
    SourceSeats.height (k+2) (baseCopies k q)) : Units slots ≃ (regularUnits (q:=q) own oldL oldC ⊕ markerUnits k r q) := by
  let dummy:OrdinaryMenu.Tensors own ℤ:=fun _ _=>0
  let H:=OrdinaryMenu.baseline (h:=q) own oldL oldC dummy
  let hid:=MarkedSeats.wire (OrdinaryMenu.splitCopies (k+2) q (by omega)) H (OrdinaryMenu.base own oldL oldC room)
  exact Fintype.equivOfCardEq (aux_card ((positions slots good).trans hid))

noncomputable abbrev oldSigns := NativeRename.transportedSign (oldUnits own oldL oldC slots good fit) (MarkerHost.polarity (K:=MarkedSeats.blocks (k+2) r q) (a:=k+2))

noncomputable abbrev identical : NativeRename.Iso (network own T (oldSigns own oldL oldC fit slots good))
    (OrdinaryMenu.graph (h:=q) own oldL oldC T) :=
  NativeRename.sameSigns (oldUnits own oldL oldC slots good fit) (SourceHost.subdivide own T) (MarkerHost.polarity (K:=MarkedSeats.blocks (k+2) r q) (a:=k+2))

variable (l:V→Word (k+2) r) (c:E→Word (k+2) r)
  (classes:∀e,cell (seat (slots e) 0)=originalClass own l c e)
  (g₀:Fin r) (core:∀v,l v 0=g₀)

noncomputable abbrev samePack := NativeRename.transport (identical own oldL oldC T fit slots good)
  (backPack own slots good T (oldSigns own oldL oldC fit slots good))

noncomputable abbrev sameGroups (d:Fin (k+2)) := NativeRename.owners (identical own oldL oldC T fit slots good) _
  (backGroups own l c slots good classes T (oldSigns own oldL oldC fit slots good) d)

set_option maxHeartbeats 1200000 in
include core in
/-- In a single identically typed signed ordinary host, hide low
digits at every first probe and expose its hard count through the
positive adjacent zero-mode child at the whole a+1 digit window. -/
theorem same_host_window (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^((k+2)+1)=0) (g:Fin r) :
    contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) (origin (k+2)+1) 0
      (samePack own oldL oldC T fit slots good) (sameGroups own oldL oldC T fit slots good l c classes 0)
      (ZeroMode.empty _ 0 n) g)=if g=g₀ then contraction (SourceHost.subdivide own T) else 1 := by
  rw [NativeRename.returns]
  exact exposed_window own l c slots good classes T _ g₀ core φ hp g

#print axioms oldUnits
#print axioms identical
#print axioms same_host_window

end Paper7.ExposureSeats
