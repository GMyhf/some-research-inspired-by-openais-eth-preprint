import Paper7.NormalBarrierAxSharp

/-! Realization of the NB2 extremizer on the specified original w labelled
Boolean inputs for every 1 ≤ d ≤ w, including the one-bit remainder. -/

namespace Paper7.NormalBarrier.AxSharp

open scoped BigOperators

private theorem pack {V : Type*} [DecidableEq V] (sizes : List ℕ) (room : Finset V)
    (positive : ∀ k ∈ sizes, 0 < k) (fits : sizes.sum ≤ room.card) :
    ∃ T : Finset (Finset V), (∀ A ∈ T, A ⊆ room ∧ A.card ∈ sizes) ∧
      T.toSet.PairwiseDisjoint id ∧ T.card = sizes.length ∧ (unionOf T).card = sizes.sum := by
  classical
  induction sizes generalizing room with
  | nil => exact ⟨∅, by simp, by simp, by simp, by simp [unionOf]⟩
  | cons s ss ih =>
    have pos := positive s (by simp)
    simp only [List.sum_cons] at fits
    obtain ⟨A, subA, cA⟩ := Finset.exists_subset_card_eq (s := room) (n := s) (by omega)
    have remaining := Finset.card_sdiff_add_card_eq_card subA
    obtain ⟨T, contained, dis, nT, cT⟩ := ih (room \ A)
      (fun k hk => positive k (List.mem_cons_of_mem _ hk)) (by omega)
    have outside (B : Finset V) (hB : B ∈ T) : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hi hiB
      exact (Finset.mem_sdiff.mp ((contained B hB).1 hiB)).2 hi
    have fresh : A ∉ T := by
      intro hA
      have empty : A = ∅ := disjoint_self.mp (outside A hA)
      rw [empty, Finset.card_empty] at cA
      omega
    refine ⟨insert A T, ?_, ?_, ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact ⟨subA, by simp [cA]⟩
      · exact ⟨(contained B hB).1.trans Finset.sdiff_subset, List.mem_cons_of_mem _ (contained B hB).2⟩
    · intro B hB C hC hne
      rcases Finset.mem_insert.mp hB with eB | tB
      · subst B
        rcases Finset.mem_insert.mp hC with eC | tC
        · exact (hne eC.symm).elim
        · exact outside _ tC
      · rcases Finset.mem_insert.mp hC with eC | tC
        · subst C
          exact (outside _ tB).symm
        · exact dis tB tC hne
    · simp [fresh, nT]
    · have separate : Disjoint A (unionOf T) := by
        rw [Finset.disjoint_left]
        intro i hi hu
        obtain ⟨B,hB,hit⟩ := Finset.mem_biUnion.mp hu
        exact Finset.disjoint_left.mp (outside B hB) hi hit
      have un : unionOf (insert A T) = A ∪ unionOf T := by simp [unionOf]
      rw [un, Finset.card_union_of_disjoint separate, cA, cT, List.sum_cons]

/-- The original count has exactly the stated power of two as a factor.
Blocks of size d are used first. A final block is kept precisely when it
has at least two bits. The final bit alone, when present, is free. -/
theorem extremizer (w d : ℕ) (hd : 1 ≤ d) (hdw : d ≤ w) :
    ∃ T : Finset (Finset (Fin w)), (∀ A ∈ T, A.card ≤ d) ∧
      ∃ z : ℤ, Odd z ∧ (trueCount T : ℤ) = (2 : ℤ) ^ ((w-1)/d) * z := by
  classical
  by_cases linear : d = 1
  · subst d
    let i : Fin w := ⟨0, by omega⟩
    let T : Finset (Finset (Fin w)) := {{i}}
    refine ⟨T, by simp [T], 1, by decide, ?_⟩
    have count := disjoint_count T (by simp [T])
    simp [T, unionOf] at count
    have pw : (2 : ℤ) ^ w = 2 * 2 ^ (w-1) := by
      rw [← pow_succ']; congr 1; omega
    rw [pw] at count
    dsimp [T]
    simp only [Nat.div_one, mul_one]
    linarith only [count]
  · have hd2 : 2 ≤ d := by omega
    let q := (w-1)/d
    let r := (w-1)%d+1
    have rpos : 0 < r := by dsimp [r]; omega
    have bound : r ≤ d := by
      dsimp [r]
      exact Nat.succ_le_of_lt (Nat.mod_lt _ (by omega))
    have total : q*d+r = w := by
      have h := Nat.mod_add_div (w-1) d
      dsimp [q,r]; rw [Nat.mul_comm] at h; omega
    let tail : List ℕ := if r = 1 then [] else [r]
    let sizes := List.replicate q d ++ tail
    have valid : ∀ a ∈ sizes, 2 ≤ a ∧ a ≤ d := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · have eq := List.eq_of_mem_replicate ha
        omega
      · by_cases one : r = 1
        · simp [tail,one] at ha
        · simp [tail,one] at ha
          omega
    have full : sizes.sum ≤ w := by
      by_cases one : r = 1 <;> simp [sizes,tail,one,List.sum_replicate] <;> omega
    obtain ⟨T, inside, dis, number, used⟩ := pack sizes (Finset.univ : Finset (Fin w))
      (fun a ha => by have h := valid a ha; omega) (by simpa using full)
    have countblocks : 0 < T.card := by
      by_cases one : r = 1
      · have qpos : 0 < q := by
          apply Nat.pos_of_ne_zero
          intro eq
          rw [eq, one] at total
          simp only [Nat.zero_mul, Nat.zero_add] at total
          omega
        simpa [number,sizes,tail,one] using qpos
      · simp [number,sizes,tail,one]
    obtain ⟨z,odd,eq⟩ := sharp_for_blocks T dis (Finset.card_pos.mp countblocks)
      (fun A hA => (valid _ (inside A hA).2).1)
    refine ⟨T, fun A hA => (valid _ (inside A hA).2).2, z, odd, ?_⟩
    have exponent : w - (unionOf T).card + T.card - 1 = q := by
      rw [number, used]
      by_cases one : r = 1
      · have num : sizes.length = q := by simp [sizes,tail,one]
        have cells : sizes.sum = q*d := by simp [sizes,tail,one,List.sum_replicate]
        rw [num,cells]
        rw [one] at total
        omega
      · have num : sizes.length = q+1 := by simp [sizes,tail,one]
        have cells : sizes.sum = w := by simpa [sizes,tail,one,List.sum_replicate] using total
        rw [num,cells]
        omega
    simpa only [Fintype.card_fin,exponent] using eq

/-- Divisibility is universal and strengthening the exponent by even one
fails on an actual degree-bounded Boolean program at every size. -/
theorem optimal_exponent (w d : ℕ) (hd : 1 ≤ d) (hdw : d ≤ w) :
    (∀ T : Finset (Finset (Fin w)), (∀ A ∈ T, A.card ≤ d) →
      (2 : ℤ) ^ ((w-1)/d) ∣ (trueCount T : ℤ)) ∧
    (∃ T : Finset (Finset (Fin w)), (∀ A ∈ T, A.card ≤ d) ∧
      ¬ (2 : ℤ) ^ (((w-1)/d)+1) ∣ (trueCount T : ℤ)) := by
  constructor
  · intro T width
    simpa only [Fintype.card_fin] using ax_divides T d hd width
  · obtain ⟨T, width, z, odd, eq⟩ := extremizer w d hd hdw
    refine ⟨T, width, ?_⟩
    rw [eq, pow_succ, mul_dvd_mul_iff_left (by positivity)]
    exact fun h => Int.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr h)

end Paper7.NormalBarrier.AxSharp

#print axioms Paper7.NormalBarrier.AxSharp.extremizer
#print axioms Paper7.NormalBarrier.AxSharp.optimal_exponent
