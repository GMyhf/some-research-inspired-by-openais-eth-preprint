import HighModeSourceABI

namespace SharpETH.HighLaunch
open scoped BigOperators
open SharpETH.Compact
set_option autoImplicit false
set_option warningAsError true

theorem raw_count_eq_native (q : NativeIncidenceEnvelope.Query) (H : Finset (Fin q.n)) :
    (Query.mk q.n H q.rows).sourceCount = NativeSourceCount.sourceCount q := by
  classical
  have row (A : Finset (Fin q.n)) (r : List (Finset (Fin q.n))) :
      HighSubstitute.residue r A = 0 ↔ (2 : Int) ∣ (monomialCount r A : Int) := by
    rw [HighSubstitute.residue_eq, ZMod.natCast_eq_zero_iff]
    change ((2 : Nat) ∣ monomialCount r A) ↔ ((2 : Nat) : Int) ∣ (monomialCount r A : Int)
    rw [Int.ofNat_dvd]
  have flags (A : Finset (Fin q.n)) :
      q.rows.all (fun r => decide (HighSubstitute.residue r A = 0)) = true ↔
        ∀ i : Fin q.rows.length, (2 : Int) ∣ (monomialCount (q.rows.get i) A : Int) := by
    rw [List.all_eq_true]
    constructor
    · intro yes i
      exact (row ..).mp (of_decide_eq_true (yes _ (List.get_mem q.rows i)))
    · intro yes r hr
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
      exact decide_eq_true ((row ..).mpr (hi ▸ yes i))
  unfold Query.sourceCount sourceIndicator NativeSourceCount.sourceCount countEven
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  by_cases p : q.rows.all (fun r => decide (HighSubstitute.residue r A = 0)) = true
  · simp only [if_pos p, if_pos ((flags A).mp p)]
  · simp only [if_neg p, if_neg (fun h => p ((flags A).mpr h))]

#print axioms raw_count_eq_native
end SharpETH.HighLaunch
