import Paper7.FourCloneMomentGraphLabels
import Paper7.FourCloneMomentPinAddresses
import Paper7.FourCloneMomentOccupancy

/-! The position recovered by inverting the actual old unary wire
has different source and target symbols at coordinate zero in its
own physical packet, for every realized graph-only tape. -/
noncomputable section
namespace Paper7.FourCloneMoment.Label
open CNF NativeNetwork NativePhysicalSlots NativePhysicalSlots.Packing NativeDfsNetwork SourceSeats ModeLabels Locations
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a E:ℕ} (id:Fin E≃Wire G) (x:Key G K→Tape a)
abbrev rows (p:Literal G):=label G key x (.inl p)
abbrev cols (v:Column G):=label G key x (.inr v)
abbrev actual:=originalPacking (R:=R) G regular σ id (rows G key x) (cols G key x) (Nat.zero_lt_succ a)
abbrev sheet:=originalChart (R:=R) G regular σ id (rows G key x) (cols G key x) (Nat.zero_lt_succ a) 0
abbrev symbols_:=NativePhysicalSlots.symbols (labels (physicalTag G key regular id x)) (0:Fin (a+1))
theorem pin_crosses (v:V):
    let t:=tileOf G regular σ (actual (R:=R) G key regular σ id x) (sheet G key regular σ id x) v
    src (symbols_ G key regular id x) t.1 t.2.2≠dst (symbols_ G key regular id x) t.1 t.2.2:=by
  let tag:=physicalTag G key regular id x;let m:=mark G id;let loc:=Seats.place tag m (Nat.zero_lt_succ a)
  let e:=id.symm (pinWire G v);let s:=symbols_ G key regular id x
  let t:=tileOf G regular σ (actual (R:=R) G key regular σ id x) (sheet G key regular σ id x) v
  have p:t.1=(loc e).1:=rfl
  have eq_:=Seats.symbols_exact tag m (Nat.zero_lt_succ a) e 0
  have diff:(tag e).1 0≠(tag e).2 0:=by
    change (wire G key regular x (id (id.symm (pinWire G v)))).1 0≠(wire G key regular x (id (id.symm (pinWire G v)))).2 0
    rw [Equiv.apply_symm_apply];exact unequal G key regular x v
  have src_:rowTag s 0 (loc e).1 (loc e).2≠colTag s 0 (loc e).1 (loc e).2:=fun h=>diff (eq_.1.symm.trans (h.trans eq_.2))
  change src s t.1 t.2.2≠dst s t.1 t.2.2
  intro h
  rw [p] at h
  unfold src dst at h;unfold rowTag colTag at src_
  cases a_:digit 0 t.2.2.val <;>cases b_:digit 0 (loc e).2.val <;>simp only [a_,b_,Bool.not_false,Bool.not_true] at h src_ <;>solve_by_elim [Eq.symm]
end Paper7.FourCloneMoment.Label
#print axioms Paper7.FourCloneMoment.Label.pin_crosses
