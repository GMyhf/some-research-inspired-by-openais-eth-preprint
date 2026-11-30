import Paper7.FinitePrecisionCreationObservation
import Paper7.FinitePrecisionGuardedMonotone

/-! The minimum observational width of the actual P5 table, including
the sharp eventually t-2 value and the explicit threshold 3t>b+18. -/

namespace Paper7.CreationPrice

open FinitePrecision CanonicalLift CorrelatedDegree TruncatedProbeMenu Finset
open scoped Classical
noncomputable section

def observationAdmitted (t b : ℕ) : Finset ℕ :=
  (range (t+1)).filter (fun c=>ProgressionNewton.cost c (2^(t-c)-1)≤creation t b)

theorem observationAdmitted_nonempty (t b : ℕ) : (observationAdmitted t b).Nonempty := by
  refine ⟨t,?_⟩
  simp [observationAdmitted,ProgressionNewton.cost,factOrder]

def observationWidth (t b : ℕ) : ℕ :=
  (observationAdmitted t b).min' (observationAdmitted_nonempty t b)

theorem observationWidth_spec (t b : ℕ) :
    observationWidth t b≤t ∧
      ProgressionNewton.cost (observationWidth t b) (2^(t-observationWidth t b)-1)≤creation t b := by
  have mem:=Finset.min'_mem (observationAdmitted t b) (observationAdmitted_nonempty t b)
  change observationWidth t b∈observationAdmitted t b at mem
  simp only [observationAdmitted,mem_filter,mem_range] at mem
  exact ⟨by omega,mem.2⟩

theorem observation_iff_width (t b c : ℕ) (positive : 1≤t) :
    (∀j : Fin (q t),Guarded (fun i x=>(atomic t i x : Base)) c (fun _=>True) (creation t b+1)
      (fun x=>(table t b j x : Word (creation t b+1)))) ↔ observationWidth t b≤c := by
  constructor
  · intro h
    by_cases depth : c≤t
    · have enough:=(observation_exact t b c positive depth).mp h
      exact Finset.min'_le (observationAdmitted t b) c
        (by simp only [observationAdmitted,mem_filter,mem_range];exact ⟨by omega,enough⟩)
    · exact (observationWidth_spec t b).1.trans (by omega)
  · intro enough j
    exact (observation_upper t b (observationWidth t b) (observationWidth_spec t b).1
      (observationWidth_spec t b).2 j).monotone enough

theorem observation_column_iff_width (t b c : ℕ) (positive : 1≤t) :
    Guarded (fun i x=>(atomic t i x : Base)) c (fun _=>True) (creation t b+1)
      (fun x=>(table t b (columnOne t positive) x : Word (creation t b+1))) ↔ observationWidth t b≤c := by
  constructor
  · intro h
    by_cases depth : c≤t
    · have enough:=observation_lower t b c positive depth h
      apply (observation_iff_width t b c positive).mp
      exact fun j=>observation_upper t b c depth enough j
    · exact (observationWidth_spec t b).1.trans (by omega)
  · intro enough
    exact (observation_iff_width t b c positive).mpr enough (columnOne t positive)

theorem observation_eventual (t b : ℕ) (large : b+18<3*t) : observationWidth t b=t-2 := by
  have positive : 1≤t := by omega
  have two : t-(t-2)=2 := by omega
  have three : t-(t-3)=3 := by omega
  have fact3 : factOrder 3=1 := by simpa using factorial_before_power 2
  have fact7 : factOrder 7=4 := by simpa using factorial_before_power 3
  have good : ProgressionNewton.cost (t-2) (2^(t-(t-2))-1)≤creation t b := by
    rw [two]
    change (t-2)*3+factOrder 3≤creation t b
    rw [fact3]
    unfold creation
    omega
  have bad : ¬ProgressionNewton.cost (t-3) (2^(t-(t-3))-1)≤creation t b := by
    rw [three]
    change ¬(t-3)*7+factOrder 7≤creation t b
    rw [fact7]
    unfold creation
    omega
  have upper : observationWidth t b≤t-2 := by
    apply (observation_iff_width t b (t-2) positive).mp
    exact fun j=>observation_upper t b (t-2) (by omega) good j
  have lower : t-2≤observationWidth t b := by
    by_contra small
    have all:=(observation_iff_width t b (t-3) positive).mpr (by omega)
    exact bad ((observation_exact t b (t-3) positive (by omega)).mp all)
  exact Nat.le_antisymm upper lower

#print axioms observation_iff_width
#print axioms observation_column_iff_width
#print axioms observation_eventual

end
end Paper7.CreationPrice
