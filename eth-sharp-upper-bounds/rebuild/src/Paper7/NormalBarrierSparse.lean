import Paper7.CapacityPatternsFinite
import Paper7.QueryBarrier
import Mathlib.Data.Nat.Log

/-! The exact NB2b test ball. With arbitrary signed coefficients in an
additive group, an explicit minority split isolates a nonzero coefficient
using at most log2(s) zero constraints. Evaluations are those of the
actual square-free polynomial at Boolean input rows. -/

namespace Paper7.NormalBarrier
open scoped BigOperators
open CapacityPatternsFinite

variable {V R:Type*} [DecidableEq V] [AddCommGroup R]

/-- Evaluate the sum of distinct square-free terms at the Boolean input
whose zero positions are precisely D. -/
def moment (T:Finset (Finset V)) (c:Finset V→R) (D:Finset V) : R :=
  ∑A∈T,if Disjoint A D then c A else 0

theorem moment_absent (T:Finset (Finset V)) (c:Finset V→R) (D:Finset V) (i:V) :
    moment (T.filter (fun A => i∉A)) c D=moment T c (insert i D) := by
  unfold moment
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h:i∈A <;> simp [Finset.disjoint_insert_right,h]

theorem moment_split (T:Finset (Finset V)) (c:Finset V→R) (D:Finset V) (i:V) :
    moment (T.filter (fun A => i∈A)) c D + moment (T.filter (fun A => i∉A)) c D=moment T c D := by
  exact Finset.sum_filter_add_sum_filter_not T (fun A => i∈A) _

private theorem singleton_test {T:Finset (Finset V)} (c:Finset V→R) (nonzero:∀A∈T,c A≠0) (one:T.card=1) :
    moment T c ∅≠0 := by
  obtain ⟨A,rfl⟩ := Finset.card_eq_one.mp one
  simpa [moment] using nonzero A (by simp)

/-- The source halving proof with the finite powers of two still visible.
Disagreeing incidences split a table of coefficients into two nonempty
parts. Every zero-list evaluation of the absent side is an additional
zero constraint. The present-side evaluation is a difference of two
evaluations of the original list. -/
theorem sparse_hit (k:ℕ) (T:Finset (Finset V)) (c:Finset V→R) (ne:T.Nonempty)
    (nonzero:∀A∈T,c A≠0) (small:T.card<2^(k+1)) : ∃D:Finset V,D.card≤k ∧ moment T c D≠0 := by
  induction k generalizing T with
  | zero =>
    have pos := Finset.card_pos.mpr ne
    refine ⟨∅,by simp,singleton_test c nonzero ?_⟩
    norm_num at small
    omega
  | succ k ih =>
    by_cases one:T.card=1
    · exact ⟨∅,by simp,singleton_test c nonzero one⟩
    have many : 1<T.card := by have pos := Finset.card_pos.mpr ne; omega
    obtain ⟨A,hA,B,hB,distinct⟩ := Finset.one_lt_card.mp many
    have separate : ∃i:V,(i∈A ∧ i∉B) ∨ (i∈B ∧ i∉A) := by
      by_contra! none
      apply distinct
      ext i
      exact ⟨(none i).1,(none i).2⟩
    obtain ⟨i,diff⟩ := separate
    let hi := T.filter (fun C => i∈C)
    let lo := T.filter (fun C => i∉C)
    have exist : hi.Nonempty ∧ lo.Nonempty := by
      rcases diff with ab|ba
      · exact ⟨⟨A,Finset.mem_filter.mpr ⟨hA,ab.1⟩⟩,⟨B,Finset.mem_filter.mpr ⟨hB,ab.2⟩⟩⟩
      · exact ⟨⟨B,Finset.mem_filter.mpr ⟨hB,ba.1⟩⟩,⟨A,Finset.mem_filter.mpr ⟨hA,ba.2⟩⟩⟩
    have total : hi.card+lo.card=T.card := by
      simpa [hi,lo] using Finset.sum_filter_add_sum_filter_not T (fun C => i∈C) (fun _ => (1:ℕ))
    rw [pow_succ 2 (k+1)] at small
    by_cases low : lo.card<2^(k+1)
    · obtain ⟨D,weight,wit⟩ := ih lo exist.2 (fun C hz => nonzero C (Finset.mem_filter.mp hz).1) low
      exact ⟨insert i D,(Finset.card_insert_le ..).trans (by omega),fun z => wit ((moment_absent T c D i).trans z)⟩
    · have high : hi.card<2^(k+1) := by omega
      obtain ⟨D,weight,wit⟩ := ih hi exist.1 (fun C hz => nonzero C (Finset.mem_filter.mp hz).1) high
      by_cases h:moment T c D=0
      · refine ⟨insert i D,(Finset.card_insert_le ..).trans (by omega),fun z => wit ?_⟩
        have rel := moment_split T c D i
        rw [moment_absent,z,h,add_zero] at rel
        exact rel
      · exact ⟨D,by omega,h⟩

theorem sparse_radius [Fintype V] (T:Finset (Finset V)) (c:Finset V→R) (t:ℕ) (ne:T.Nonempty)
    (nonzero:∀A∈T,c A≠0) (size:T.card≤t) :
    ∃D∈informationSet V (min (Fintype.card V) (Nat.log 2 t)), moment T c D≠0 := by
  obtain ⟨D,h,wit⟩ := sparse_hit (Nat.log 2 t) T c ne nonzero (size.trans_lt (Nat.lt_pow_succ_log_self (by decide) _))
  exact ⟨D,mem_informationSet.mpr (le_min (Finset.card_le_univ _) h),wit⟩

end Paper7.NormalBarrier

#print axioms Paper7.NormalBarrier.sparse_hit
#print axioms Paper7.NormalBarrier.sparse_radius
