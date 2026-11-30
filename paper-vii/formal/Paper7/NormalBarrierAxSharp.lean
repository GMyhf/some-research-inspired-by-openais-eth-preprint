import Paper7.NormalBarrierCounting
import Mathlib.Algebra.Ring.Int.Parity

/-! The sharp binary Ax exponent in NB2. The inputs to the count are the
ordinary Boolean rows of the same square-free ANF as in `ax_divides`. -/

namespace Paper7.NormalBarrier.AxSharp

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact signed count for the XOR of ANDs on pairwise disjoint blocks.
All coordinates outside the union of the blocks are free. -/
theorem disjoint_count (T : Finset (Finset V)) (dis : T.toSet.PairwiseDisjoint id) :
    (2 : ℤ) ^ Fintype.card V - 2 * (trueCount T : ℤ) =
      2 ^ (Fintype.card V - (unionOf T).card) * ∏ A ∈ T, (2 ^ A.card - 2) := by
  classical
  let term (J : Finset (Finset V)) : ℤ :=
    (-2) ^ J.card * 2 ^ (Fintype.card V - (unionOf J).card)
  have signs : (2 : ℤ) ^ Fintype.card V - 2 * (trueCount T : ℤ) =
      ∑ J ∈ T.powerset, term J := by
    rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset T), count_expansion, sumCount]
    have total : (∑ J ∈ T.powerset.erase ∅, term J) =
        (-2) * ∑ J ∈ T.powerset.erase ∅,
          (-2 : ℤ) ^ (J.card-1) * 2 ^ (Fintype.card V - (unionOf J).card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J hJ
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hJ))
      have eq : J.card = J.card - 1 + 1 := by omega
      dsimp [term]
      conv_lhs => enter [1, 2]; rw [eq]
      rw [pow_succ']
      ring
    rw [total]
    simp only [term, Finset.card_empty, pow_zero, one_mul, unionOf, Finset.biUnion_empty, Nat.sub_zero]
    ring
  rw [signs]
  have factors : (∏ A ∈ T, ((2 : ℤ) ^ A.card - 2)) =
      ∑ J ∈ T.powerset, (-2 : ℤ) ^ J.card * ∏ A ∈ T \ J, (2 : ℤ) ^ A.card := by
    convert Finset.prod_add (fun _ : Finset V => (-2 : ℤ)) (fun A => (2 : ℤ) ^ A.card) T using 1
    · apply Finset.prod_congr rfl
      intro A _
      ring
    · simp
  rw [factors, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  have sub := Finset.mem_powerset.mp hJ
  have subdis : J.toSet.PairwiseDisjoint id := dis.subset sub
  have hT : (unionOf T).card = ∑ A ∈ T, A.card := Finset.card_biUnion dis
  have hJ' : (unionOf J).card = ∑ A ∈ J, A.card := Finset.card_biUnion subdis
  have sizes := Finset.sum_sdiff (f := fun A : Finset V => A.card) sub
  change (∑ A ∈ T \ J, A.card) + (∑ A ∈ J, A.card) = ∑ A ∈ T, A.card at sizes
  have space := Finset.card_le_univ (unionOf T)
  have exponent : Fintype.card V - (unionOf J).card =
      Fintype.card V - (unionOf T).card + ∑ A ∈ T \ J, A.card := by omega
  dsimp only [term]
  rw [exponent, pow_add, Finset.prod_pow_eq_pow_sum]
  ring

private theorem even_pow_two (n : ℕ) (h : 0 < n) : Even ((2 : ℤ) ^ n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [pow_succ']
  exact even_two_mul _

omit [Fintype V] in
private theorem odd_factors (T : Finset (Finset V)) (size : ∀ A ∈ T, 2 ≤ A.card) :
    ∃ z : ℤ, Odd z ∧ (∏ A ∈ T, ((2 : ℤ) ^ A.card - 2)) = 2 ^ T.card * z := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert A T fresh ih =>
    obtain ⟨z, hz, val⟩ := ih (fun B hB => size B (Finset.mem_insert_of_mem hB))
    have card := size A (Finset.mem_insert_self _ _)
    have split : A.card = (A.card-1)+1 := by omega
    have ofac : Odd ((2 : ℤ) ^ (A.card-1)-1) :=
      (even_pow_two _ (by omega)).sub_odd (by decide : Odd (1 : ℤ))
    refine ⟨(2 ^ (A.card-1)-1)*z, ofac.mul hz, ?_⟩
    rw [Finset.prod_insert fresh, Finset.card_insert_of_notMem fresh, val, pow_succ]
    conv_lhs => enter [1, 1, 2]; rw [split]
    rw [pow_succ]
    ring

/-- The exact valuation holds for every nonempty such block choice,
including any number of free bits. -/
theorem sharp_for_blocks (T : Finset (Finset V)) (dis : T.toSet.PairwiseDisjoint id)
    (ne : T.Nonempty) (size : ∀ A ∈ T, 2 ≤ A.card) :
    ∃ z : ℤ, Odd z ∧ (trueCount T : ℤ) =
      (2 : ℤ) ^ (Fintype.card V - (unionOf T).card + T.card - 1) * z := by
  obtain ⟨u, hu, product⟩ := odd_factors T size
  have eq := disjoint_count T dis
  rw [product, ← mul_assoc, ← pow_add] at eq
  have union_card : (unionOf T).card = ∑ A ∈ T, A.card := Finset.card_biUnion dis
  have large : 2 * T.card ≤ (unionOf T).card := by
    rw [union_card]
    simpa [Nat.mul_comm] using Finset.sum_le_sum size
  let k := Fintype.card V - (unionOf T).card + T.card
  have space := Finset.card_le_univ (unionOf T)
  have pos := Finset.card_pos.mpr ne
  have gap : k < Fintype.card V := by dsimp [k]; omega
  have kp : 0 < k := by dsimp [k]; omega
  have pow_total : (2 : ℤ) ^ Fintype.card V = 2 ^ k * 2 ^ (Fintype.card V - k) := by
    rw [← pow_add, Nat.add_sub_of_le gap.le]
  refine ⟨(2 : ℤ) ^ (Fintype.card V - k) - u,
    (even_pow_two _ (by omega)).sub_odd hu, ?_⟩
  change (trueCount T : ℤ) = 2 ^ (k-1) * _
  change (2 : ℤ) ^ Fintype.card V - 2 * (trueCount T : ℤ) = 2 ^ k * u at eq
  rw [pow_total, show (2 : ℤ) ^ k = 2 * 2 ^ (k-1) by rw [← pow_succ']; congr 1; omega] at eq
  linarith only [eq]

end Paper7.NormalBarrier.AxSharp

#print axioms Paper7.NormalBarrier.AxSharp.disjoint_count
#print axioms Paper7.NormalBarrier.AxSharp.sharp_for_blocks
