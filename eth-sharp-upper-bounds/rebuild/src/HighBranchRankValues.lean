import HighBranchRankMask
import HighBranchCount

namespace SharpETH.HighLaunch
open Paper7 Paper7.NativePhysicalSlots
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true

def highSlots (q : Query) : Fin (Width q) ≃ q.H where
  toFun := atHigh q
  invFun v := ordinal (flags q) v.val (decide_eq_true v.property)
  left_inv i := ordinal_occupied (flags q) i
  right_inv v := Subtype.ext (occupied_ordinal (flags q) v.val (decide_eq_true v.property))

theorem width_eq_card (q : Query) : Width q = q.H.card := by
  simpa using Fintype.card_congr (highSlots q)

def branchAt (q : Query) (rank : Fin (2^Width q)) (v : q.H) : Bool :=
  rank.val.testBit ((highSlots q).symm v).val

theorem branchAt_full (q : Query) : Function.Bijective (branchAt q) := by
  apply (Fintype.bijective_iff_injective_and_card (branchAt q)).2
  constructor
  · intro a b eq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<Width q
    · have e := congrFun eq (highSlots q ⟨i,hi⟩)
      simpa [branchAt] using e
    · have up : 2^Width q ≤ (2:ℕ)^i :=
        Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
      rw [Nat.testBit_lt_two_pow (a.isLt.trans_le up),Nat.testBit_lt_two_pow (b.isLt.trans_le up)]
  · simp [width_eq_card]

theorem compressed_at (q : Query) (rank : Fin (2^Width q)) :
    List.ofFn (compressed q (branchAt q rank)) = packRank q rank.val := by
  rw [packRank,Paper7.NativeDfsLeaf.MaskFile.mask,NativeBinary.low_digits]
  congr 1
  funext j
  change rank.val.testBit ((highSlots q).symm ((highSlots q) j)).val = _
  rw [(highSlots q).symm_apply_apply]

noncomputable def rankCount (q : Query) (i : ℕ) : ℕ :=
  ∑ j : Fin (2^Width q), if j.val < i then q.liveCount (branchAt q j) else 0

theorem rankCount_zero (q : Query) : rankCount q 0 = 0 := by simp [rankCount]

theorem rankCount_total (q : Query) : rankCount q (2^Width q) = q.sourceCount := by
  classical
  calc
    rankCount q (2^Width q) = ∑ j : Fin (2^Width q), q.liveCount (branchAt q j) := by
      unfold rankCount
      apply Finset.sum_congr rfl
      intro j _
      exact if_pos j.isLt
    _ = ∑ h : q.H→Bool, q.liveCount h := Fintype.sum_equiv
      (Equiv.ofBijective _ (branchAt_full q)) _ _ (fun _=>rfl)
    _ = _ := recombine q

theorem rankCount_bound (q : Query) (i : ℕ) : rankCount q i ≤ 2^q.n := by
  classical
  refine le_trans ?_ ((rankCount_total q).symm ▸ q.source_count_bound)
  apply Finset.sum_le_sum
  intro j _
  rw [if_pos j.isLt]
  split <;> omega

theorem rankCount_next (q : Query) (i : Fin (2^Width q)) :
    rankCount q (i.val+1) = rankCount q i.val + q.liveCount (branchAt q i) := by
  classical
  unfold rankCount
  calc
    _ = ∑ j : Fin (2^Width q),
        ((if j.val < i.val then q.liveCount (branchAt q j) else 0) +
        (if j=i then q.liveCount (branchAt q j) else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h:j=i
      · subst j
        simp
      · have ne : j.val ≠ i.val := fun e=>h (Fin.ext e)
        have eq : j.val < i.val+1 ↔ j.val < i.val := by omega
        simp [eq,h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp


#print axioms branchAt_full
#print axioms compressed_at
#print axioms rankCount_bound
#print axioms rankCount_next
#print axioms rankCount_total
end SharpETH.HighLaunch
