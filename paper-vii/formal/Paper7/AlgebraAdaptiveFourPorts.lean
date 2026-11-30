import Paper7.AlgebraAdaptivePureAvailability

/-! The actual retained original four-switch ports and their selected
unread physical owners.  All names refer to the original immutable CNF. -/
namespace Paper7.AdaptiveFourBranch
open Finset CopyCuts TourSampling AdaptiveUnreadCopies AdaptivePureArcs
  PermissionBundleFrame PermissionPhysicalSecret PermissionEligiblePins PermissionSecretSurvivors
  CycleCompletion SourceFourChoices SourceFourOriginal
open scoped Classical BigOperators
variable {N K : ℕ} {Q : Type}
  {s : Frame (Edge N) K} {z : Spanning (Fin N)} {B : Finset (Fin N)}
  {c : Q → Port N K → Bool} (W : Witness s z B c)

noncomputable abbrev Index := AdaptiveFour.kept (fit B) (AdaptivePureArcs.forbidden s z B) W.permutation

noncomputable def port : Index W×Fin 4 ↪ Fin N where
  toFun t := vertices B ((HCSwitch.ring (fit B) W.permutation).port (t.1.val,t.2))
  inj' := by
    intro a b h
    have eq := (HCSwitch.ring (fit B) W.permutation).port.injective ((vertices B).injective h)
    exact Prod.ext (Subtype.ext (congrArg (fun t : Fin (blocks B)×Fin 4 => t.1) eq))
      (congrArg (fun t : Fin (blocks B)×Fin 4 => t.2) eq)

noncomputable def pathArc (i : Index W) (h : Bool×Fin 3) : Edge N :=
  arcs B ((step h).trans (seat (project (SourceFourSpread.actual (fit B) i.val) W.permutation)))

theorem location (i : Index W) (h : Bool×Fin 3) :
    (pathArc W i h).val=(port W (i,(HCSwitch.localArc h).1),port W (i,(HCSwitch.localArc h).2)) := by
  apply Prod.ext
  · change vertices B (seat (project (SourceFourSpread.actual (fit B) i.val) W.permutation) (HCSwitch.localArc h).1)=_
    exact congrArg (vertices B) (seat_actual (fit B) W.permutation i.val (HCSwitch.localArc h).1)
  · change vertices B (seat (project (SourceFourSpread.actual (fit B) i.val) W.permutation) (HCSwitch.localArc h).2)=_
    exact congrArg (vertices B) (seat_actual (fit B) W.permutation i.val (HCSwitch.localArc h).2)

theorem path_unique {i j : Index W} {h g : Bool×Fin 3} (eq : pathArc W i h=pathArc W j g) : i=j ∧ h=g := by
  have v := congrArg Subtype.val eq
  rw [location,location] at v
  have a := (port W).injective (congrArg Prod.fst v)
  have b := (port W).injective (congrArg Prod.snd v)
  exact ⟨congrArg (fun t : Index W×Fin 4 => t.1) a,
    HCSwitch.arc_table (Prod.ext (congrArg (fun t : Index W×Fin 4 => t.2) a)
      (congrArg (fun t : Index W×Fin 4 => t.2) b))⟩

theorem ports_pure (t : Index W×Fin 4) : port W t ∉ B := vertex_pure B _

theorem cardinal : Fintype.card (Index W) ≤ N/4 := by
  have cap : (Index W).card ≤ blocks B := by
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have num : number B ≤ N := by rw [number,pure_card];omega
  rw [Fintype.card_coe]
  dsimp [blocks] at cap
  omega

theorem eligible (reserved : avoided s z ⊆ B) (i : Index W) (h : Bool×Fin 3) :
    pathArc W i h ∈ (PermissionEligiblePins.eligible (physical N) s B).image Prod.fst :=
  available s z B reserved _ (W.safe i.val i.property h)

noncomputable def owner (reserved : avoided s z ⊆ B) (i : Index W) (h : Bool×Fin 3) : Fin K :=
  W.copy ⟨pathArc W i h,eligible W reserved i h⟩

def chosen (i : Index W) (b : Bool) : Fin 3 := pick W.marks i.val b

noncomputable def liveArc : Index W×Bool ↪ Edge N where
  toFun t := pathArc W t.1 (t.2,chosen W t.1 t.2)
  inj' := by
    intro a b eq
    have same := path_unique W eq
    exact Prod.ext same.1 (congrArg Prod.fst same.2)

noncomputable def liveCopy (reserved : avoided s z ⊆ B) (t : Index W×Bool) : Fin K :=
  owner W reserved t.1 (t.2,chosen W t.1 t.2)

noncomputable def pin (reserved : avoided s z ⊆ B) (t : Index W×Bool) : Port N K :=
  (liveArc W t,liveCopy W reserved t)

theorem pin_unique (reserved : avoided s z ⊆ B) : Function.Injective (pin W reserved) :=
  fun _ _ eq => (liveArc W).injective (congrArg Prod.fst eq)

theorem unread (reserved : avoided s z ⊆ B) (t : Index W×Bool) : s (pin W reserved t)=none :=
  (W.unread ⟨liveArc W t,eligible W reserved t.1 (t.2,chosen W t.1 t.2)⟩).1

theorem colour (reserved : avoided s z ⊆ B) (q : Q) (i : Index W) (h : Bool×Fin 3) :
    extend (PermissionEligiblePins.eligible (physical N) s B) c W.copy (arcs B) q
      ((step h).trans (seat (project (SourceFourSpread.actual (fit B) i.val) W.permutation))) =
        c q (pathArc W i h,owner W reserved i h) := by
  exact on_representative _ c W.copy (arcs B) q
    ⟨pathArc W i h,eligible W reserved i h⟩ _ rfl

#print axioms location
#print axioms path_unique
#print axioms cardinal
#print axioms eligible
#print axioms pin_unique
#print axioms unread
#print axioms colour
end Paper7.AdaptiveFourBranch
