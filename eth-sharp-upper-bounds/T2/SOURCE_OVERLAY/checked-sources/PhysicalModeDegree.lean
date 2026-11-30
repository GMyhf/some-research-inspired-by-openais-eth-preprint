import NativeBucketGeometry
import Mathlib.Data.Nat.Choose.Bounds

set_option autoImplicit false
namespace SharpETH.Compact.NativeBucket.Width.Menu

/-- A compact ranked bucket uses no more wires than its real number of
incidences, even when its binomial cardinality is zero or one. -/
theorem compact_width_le_incidence (a : Base) (d : Slot a → Nat) (q : Slot a) :
    (sAt a d q).width ≤ (sAt a d q).b.Ngh := by
  exact NativeRankIngress.clog_le _ _

/-- Degrees count occurrences in the actual physical wire list. Use any
projection (in particular left or right groups), keeping edge incidences
even when multiple wires have the same pair of endpoints. -/
theorem physical_group_degree {β : Type} [DecidableEq β]
    (a : Base) (d : Slot a → Nat) (side : Slot a → β) (g : β) :
    ((wirePairs a d).filter (fun q => decide (side q = g))).length ≤
      (((indices a).filter (fun q => decide (side q = g))).map
        (fun q => (sAt a d q).b.Ngh)).sum := by
  unfold wirePairs
  induction indices a with
  | nil => simp
  | cons q qs ih =>
    by_cases h : side q = g
    · simpa [List.flatMap_cons,List.filter_append,List.filter_replicate,h,
        Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
        Nat.add_le_add (compact_width_le_incidence a d q) ih
    · simpa [List.flatMap_cons,List.filter_append,List.filter_replicate,h] using ih

#print axioms compact_width_le_incidence
#print axioms physical_group_degree
end SharpETH.Compact.NativeBucket.Width.Menu


