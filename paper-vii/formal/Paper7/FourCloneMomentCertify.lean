import Paper7.FourCloneMomentOriginalPacking
import Paper7.FourCloneMomentSubdivision

/-! The explicitly chosen wires are the original negative literals
entering the implication clauses. Filling the extreme seats from
those wires enforces row separation and excludes all unary pin
columns at the last physical slot. Both conclusions hold for every
sign word on the identical graph-only placement. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open NativeNetwork NativePhysicalSlots NativePhysicalSlots.Packing SourceSeats
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a E:ℕ} (id:Fin E≃Wire G) (r:Literal G→Word a 64) (c:Column G→Word a 64) (live:0<a)
def mark (e:Fin E):Bool:=decide (∃u:V×Fin 4,id e=selected G u)
def tags (e:Fin E):Class a:=(r (id e).1,c (owner G regular (id e)))
abbrev originalPacking:=Packed.packed (network G regular R σ) id r c (mark G id) live
abbrev originalChart (i:Fin a):=Packed.chart (network G regular R σ) id r c (mark G id) live i
variable (plenty:∀cell,2*copies (tags G regular id r c)≤Seats.firstCount (tags G regular id r c) cell (mark G id))
include plenty in
theorem separate:Routing.separate (originalPacking (R:=R) G regular σ id r c live):=by
  let N:=network G regular R σ;let tag:=tags G regular id r c;let m:=mark G id
  intro e f he hf same
  have picked (w:Wire G) (hit:Routing.first (originalPacking (R:=R) G regular σ id r c live) w):∃u:V×Fin 4,w=selected G u:=by
    have initial: (Seats.place tag m live (id.symm w)).2=extreme a false:=Fin.ext ((Packed.initial N id r c m live w).mp hit)
    have emit:=Seats.marked_ends tag m live plenty (id.symm w) false initial
    have raw:∃u:V×Fin 4,id (id.symm w)=selected G u:=of_decide_eq_true emit
    simpa only [Equiv.apply_symm_apply] using raw
  obtain ⟨u,rfl⟩:=picked e he;obtain ⟨v,rfl⟩:=picked f hf
  exact congrArg (selected G) ((matching G regular).1 same)
include plenty in
theorem pin_off (v:V):¬Routing.last_ (originalPacking (R:=R) G regular σ id r c live) (pinWire G v):=by
  let N:=network G regular R σ;let tag:=tags G regular id r c;let m:=mark G id
  intro yes
  have slot:(Seats.place tag m live (id.symm (pinWire G v))).2=extreme a true:=Fin.ext ((Packed.final_ N id r c m live _).mp yes)
  have emit:=Seats.marked_ends tag m live plenty (id.symm (pinWire G v)) true slot
  obtain ⟨u,eq_⟩:(∃u:V×Fin 4,id (id.symm (pinWire G v))=selected G u):=of_decide_eq_true emit
  rw [Equiv.apply_symm_apply] at eq_
  exact (no_pin G regular u v).1 (congrArg Prod.fst eq_.symm)
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.separate
#print axioms Paper7.FourCloneMoment.CNF.pin_off
