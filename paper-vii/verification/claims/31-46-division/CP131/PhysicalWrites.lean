import Paper7.WordMultiTapeMachine
import Paper7.CircuitOracleRawWriter

/-! Physical write bounds for the frozen ordinary multitape machine.
The presence track, rather than the value of a data bit, distinguishes
an occupied zero from an initially blank cell. No word-RAM operation,
implicit padding, or already prepared buffer is counted as a fresh write. -/
namespace CP131.PhysicalWrites
open Paper7.WordSimulation.MultiTape
open Paper7.CircuitLanguages Paper7.ReductionLanguages

variable {q k B : ℕ}

/-- Every changed tape lane was under that tape's head at an earlier
actual machine step. This concerns the original transition function. -/
theorem changed_was_visited (M : Machine q k B) (C : Config q k B)
    (t : ℕ) (i : Fin k) (z : ℤ) (b : Fin B)
    (changed : (run M C t).tape i z b ≠ C.tape i z b) :
    ∃ s < t, (run M C s).head i = z := by
  induction t with
  | zero => exact (changed rfl).elim
  | succ t ih =>
    by_cases hit : z = (run M C t).head i
    · exact ⟨t, Nat.lt_succ_self t, hit.symm⟩
    · have same : (run M C (t+1)).tape i z b = (run M C t).tape i z b := by
        change (if z = (run M C t).head i then _ else _) = _
        exact if_neg hit
      obtain ⟨s, hs, pos⟩ := ih (fun eq => changed (same.trans eq))
      exact ⟨s, hs.trans (Nat.lt_succ_self t), pos⟩

/-- On a selected tape, each physical step can create at most one new
occupied cell. The addresses may be noncontiguous, but must be distinct. -/
theorem distinct_changes_cost (M : Machine q k B) (C : Config q k B)
    (t n : ℕ) (i : Fin k) (b : Fin B) (address : Fin n → ℤ)
    (unique : Function.Injective address)
    (changed : ∀ j, (run M C t).tape i (address j) b ≠ C.tape i (address j) b) :
    n ≤ t := by
  classical
  have visits : ∀ j : Fin n, ∃ s : Fin t, (run M C s.val).head i = address j := by
    intro j
    obtain ⟨s, hs, pos⟩ := changed_was_visited M C t i (address j) b (changed j)
    exact ⟨⟨s, hs⟩, pos⟩
  choose visit position using visits
  have inject : Function.Injective visit := by
    intro x y equal
    apply unique
    exact (position x).symm.trans ((congrArg (fun s : Fin t => (run M C s.val).head i) equal).trans (position y))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective visit inject

/-- A dense n-bit word uses n distinct occupied cells even when every
data digit is zero. The initial occupancy must genuinely be blank. -/
theorem dense_word_cost (M : Machine q k B) (C : Config q k B)
    (t n : ℕ) (i : Fin k) (presence : Fin B) (origin : ℤ)
    (blank : ∀ j : Fin n, C.tape i (origin+j.val) presence = false)
    (full : ∀ j : Fin n, (run M C t).tape i (origin+j.val) presence = true) :
    n ≤ t := by
  apply distinct_changes_cost M C t n i presence (fun j => origin+j.val)
  · intro x y eq
    apply Fin.ext
    exact_mod_cast (add_left_cancel eq : (x.val : ℤ) = (y.val : ℤ))
  · intro j
    rw [blank j, full j]
    decide

/-- Exact relation to the CP131 source-cell encoding: lane 1 marks every
digit as present, including a zero digit. -/
theorem source_presence (x : Input) (j : Fin x.1) :
    Relativized.RawWriter.sourceCell x (j.val : ℤ) 1 = true := by
  simp [Relativized.RawWriter.sourceCell, j.isLt]

theorem original_dense_encoding_cost (M : Machine q k 2) (C : Config q k 2)
    (t : ℕ) (i : Fin k) (origin : ℤ) (x : Input)
    (blank : ∀ j : Fin x.1, C.tape i (origin+j.val) 1 = false)
    (printed : ∀ j : Fin x.1,
      (run M C t).tape i (origin+j.val) 1 = Relativized.RawWriter.sourceCell x (j.val : ℤ) 1) :
    x.1 ≤ t := by
  exact dense_word_cost M C t x.1 i 1 origin blank
    (fun j => (printed j).trans (source_presence x j))

/-- If the numerator of this very division is materialized at its
declared a+w dense precision, w>0 forces at least a+1 physical steps.
The premise states real occupancy in an actual machine configuration;
a width declaration alone does not satisfy it. -/
theorem actual_division_write_cost (M : Machine q k B) (C : Config q k B)
    (t a w : ℕ) (positive : 0 < w) (i : Fin k) (presence : Fin B) (origin : ℤ)
    (blank : ∀ j : Fin (a+w), C.tape i (origin+j.val) presence = false)
    (materialized : ∀ j : Fin (a+w), (run M C t).tape i (origin+j.val) presence = true) :
    a+1 ≤ t := by
  have lower := dense_word_cost M C t (a+w) i presence origin blank materialized
  omega

/-- The numerical exponential bound and physical bound concern the
same exponent and the same supplied machine run. -/
theorem exponential_write_cost (M : Machine q k B) (C : Config q k B)
    (t a w threshold : ℕ) (large : 2^threshold ≤ a+1) (positive : 0 < w)
    (i : Fin k) (presence : Fin B) (origin : ℤ)
    (blank : ∀ j : Fin (a+w), C.tape i (origin+j.val) presence = false)
    (materialized : ∀ j : Fin (a+w), (run M C t).tape i (origin+j.val) presence = true) :
    2^threshold ≤ t :=
  large.trans (actual_division_write_cost M C t a w positive i presence origin blank materialized)

#print axioms changed_was_visited
#print axioms distinct_changes_cost
#print axioms dense_word_cost
#print axioms source_presence
#print axioms original_dense_encoding_cost
#print axioms actual_division_write_cost
#print axioms exponential_write_cost
end CP131.PhysicalWrites
