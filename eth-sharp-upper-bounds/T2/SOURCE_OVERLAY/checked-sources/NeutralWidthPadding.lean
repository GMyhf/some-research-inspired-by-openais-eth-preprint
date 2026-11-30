import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpETH.Compact.NeutralPadding
open scoped BigOperators

/-- One disconnected leaf edge per fresh pair of vertices. Its left
endpoint forces the shared bit to false, its right endpoint is constant 1.
This is a semantic padding lemma, not a claim those callback bytes exist. -/
def gate {R : Type} [Semiring R] (b : Bool) : R := if b then 0 else 1

def factor {R : Type} [CommSemiring R] {k : Nat} (bits : Fin k → Bool) : R :=
  ∏ i, gate (bits i)

theorem factors_exact {R : Type} [CommSemiring R] {k : Nat} (bits : Fin k → Bool) :
    (factor bits : R) = if bits=(fun _=>false) then 1 else 0 := by
  by_cases h:bits=(fun _=>false)
  · simp [h,factor,gate]
  · have e : ∃ i,bits i=true := by
      by_contra! bad
      apply h
      funext i
      exact Bool.eq_false_of_not_eq_true (bad i)
    obtain ⟨i,hi⟩:=e
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,gate])

theorem contraction_unchanged {X R : Type} [Fintype X] [CommSemiring R] {k : Nat} (f : X → R) :
    (∑ u : X × (Fin k → Bool), f u.1 * factor u.2) = ∑ x,f x := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [←Finset.mul_sum, factors_exact]
  simp

def extension (n E : Nat) := n-E

theorem dimensions (n E c : Nat) (hc : 1≤c) :
    E+extension n E=max n E ∧
    E+extension n E≤E+n ∧ n+1≤c*(E+extension n E+1) := by
  have h : E+extension n E=max n E := by
    unfold extension
    cases Nat.le_total n E with
    | inl e => rw [max_eq_right e];omega
    | inr e => rw [max_eq_left e];omega
  refine ⟨h,?_,?_⟩
  · unfold extension;omega
  · rw [h]
    exact (Nat.succ_le_succ (le_max_left ..)).trans (Nat.le_mul_of_pos_left _ hc)

#print axioms factors_exact
#print axioms contraction_unchanged
#print axioms dimensions
end SharpETH.Compact.NeutralPadding