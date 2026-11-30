import HighBranchCount
import NativeModeSourceCountABI

namespace SharpETH.HighLaunch
open scoped BigOperators
open SharpETH.Compact Paper7 Paper7.NativeDfsControl.Files Paper7.ReductionLanguages
set_option autoImplicit false
set_option warningAsError true

def Query.modeQuery (q : Query) (h : q.H → Bool) : NativeIncidenceEnvelope.Query :=
  ⟨(Paper7.NativePhysicalSlots.slots (LiveDomain.free (q.high h))).length, q.liveRows h⟩

theorem mode_query_file (q : Query) (h : q.H → Bool) :
    pair (tally q.n) (q.modeQuery h).input = q.request h := rfl

theorem mode_query_width (q : Query) (h : q.H → Bool) :
    (q.modeQuery h).n ≤ q.n := by
  change (Paper7.NativePhysicalSlots.slots (LiveDomain.free (q.high h))).length ≤ q.n
  exact Paper7.NativePhysicalSlots.count _

theorem mode_query_count (q : Query) (h : q.H → Bool) :
    NativeSourceCount.sourceCount (q.modeQuery h) = q.liveCount h := by
  classical
  let a := q.modeQuery h
  have row (A : Finset (Fin a.n)) (r : List (Finset (Fin a.n))) :
      HighSubstitute.residue r A = 0 ↔ (2 : Int) ∣ (monomialCount r A : Int) := by
    rw [HighSubstitute.residue_eq, ZMod.natCast_eq_zero_iff]
    change ((2 : Nat) ∣ monomialCount r A) ↔ ((2 : Nat) : Int) ∣ (monomialCount r A : Int)
    rw [Int.ofNat_dvd]
  have flags (A : Finset (Fin a.n)) :
      (q.liveRows h).all (fun r => decide (HighSubstitute.residue r A = 0)) = true ↔
        ∀ i : Fin a.rows.length, (2 : Int) ∣ (monomialCount (a.rows.get i) A : Int) := by
    rw [List.all_eq_true]
    constructor
    · intro yes i
      have yes' := yes _ (List.get_mem a.rows i)
      exact (row ..).mp (of_decide_eq_true yes')
    · intro yes r hr
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
      exact decide_eq_true ((row ..).mpr (hi ▸ yes i))
  change countEven (fun A i => monomialCount (a.rows.get i) A) = q.liveCount h
  unfold countEven Query.liveCount liveIndicator
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  by_cases p : (q.liveRows h).all (fun r => decide (HighSubstitute.residue r A = 0)) = true
  · simp only [if_pos p, if_pos ((flags A).mp p)]
  · simp only [if_neg p, if_neg (fun h => p ((flags A).mpr h))]

#print axioms mode_query_file
#print axioms mode_query_width
#print axioms mode_query_count
end SharpETH.HighLaunch
