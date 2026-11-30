import Paper7.NormalBarrierBalancedWitnessPins

/-! For every nonzero ANF of degree at most d, a fraction at least
2^(-d-1) of the original addresses both satisfy the ANF and leave at
least (n-d)/2 of the distinguished suffix coordinates zero. -/

namespace Paper7.NormalBarrier.WitnessSampling

open scoped BigOperators Classical
variable {V : Type*} [DecidableEq V] [Fintype V]

def majorityZeros (room focus : Finset V) :=
  room.powerset.filter (fun U => focus.card ≤ 2*(focus \ U).card)

omit [Fintype V] in
theorem at_least_half (room focus : Finset V) (inside : focus⊆room) :
    2^room.card ≤ 2*(majorityZeros room focus).card := by
  let G := majorityZeros room focus
  have cover : room.powerset ⊆ G ∪ G.image (fun U => room \ U) := by
    intro U hU
    have sub := Finset.mem_powerset.mp hU
    by_cases qualified : focus.card ≤ 2*(focus\U).card
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hU,qualified⟩)
    · apply Finset.mem_union_right _
      refine Finset.mem_image.mpr ⟨room\U,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,?_⟩,
        Finset.sdiff_sdiff_eq_self sub⟩
      have flip : focus \ (room\U) = focus ∩ U := by
        ext i
        simp only [Finset.mem_sdiff,Finset.mem_inter]
        have h := @inside i
        tauto
      rw [flip]
      have total := Finset.card_sdiff_add_card_inter focus U
      omega
  have all := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [Finset.card_powerset] at all
  have litt : (G.image (fun U => room\U)).card ≤ G.card := Finset.card_image_le
  change _ ≤ 2*G.card
  omega

def eligible (c : Finset V → ZMod 2) (A : Finset V) (d : ℕ) :=
  Finset.univ.filter (fun U => anf c U ≠ 0 ∧ A.card-d ≤ 2*(A\U).card)

/-- A single maximal monomial provides a different good full address
for every eligible assignment off its coordinates. -/
theorem good_fraction (c : Finset V → ZMod 2) (A : Finset V) (d : ℕ)
    (degree : degreeAtMost d c) (nonzero : ∃ X, anf c X ≠ 0) :
    2^(Fintype.card V) ≤ 2^(d+1)*(eligible c A d).card := by
  classical
  let S := supportOf c
  have present : S.Nonempty := by
    obtain ⟨X,non⟩ := nonzero
    obtain ⟨T,_,active⟩ := Finset.exists_ne_zero_of_sum_ne_zero non
    exact ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩⟩
  obtain ⟨M,hM,largest⟩ := Finset.exists_max_image S Finset.card present
  have on := (Finset.mem_filter.mp hM).2
  have small : M.card ≤ d := by by_contra! bad; exact on (degree M bad)
  have maxl (T) (sub : M⊆T) (hit : c T ≠ 0) : T=M :=
    (Finset.eq_of_subset_of_card_le sub (largest T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩))).symm
  let choice (U : Finset V) := (maximal_extension c M U on maxl).choose
  let add (U : Finset V) := choice U ∪ (U\M)
  have spec (U) : choice U ⊆ M ∧ anf c (add U)≠0 :=
    (maximal_extension c M U on maxl).choose_spec
  have recover (U : Finset V) (hU : U⊆Mᶜ) : add U \ M=U := by
    ext i
    have notM : i∈U → i∉M := fun h => Finset.mem_compl.mp (hU h)
    have getM := @(spec U).1 i
    simp only [add,Finset.mem_sdiff,Finset.mem_union]
    tauto
  let focus := A \ M
  have inside : focus ⊆ Mᶜ := fun _ hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  have injs : (majorityZeros Mᶜ focus).card ≤ (eligible c A d).card := by
    apply Finset.card_le_card_of_injOn add
    · intro U hu
      obtain ⟨room,zeros⟩ := Finset.mem_filter.mp hu
      have more : focus\U ⊆ A\add U := by
        intro i hi
        obtain ⟨⟨ia,im⟩,iu⟩ := (Finset.mem_sdiff.mp hi).imp_left Finset.mem_sdiff.mp
        refine Finset.mem_sdiff.mpr ⟨ia,?_⟩
        change i ∉ choice U ∪ (U\M)
        intro mem
        rcases Finset.mem_union.mp mem with l|r
        · exact im ((spec U).1 l)
        · exact iu (Finset.mem_sdiff.mp r).1
      have cap := Finset.card_le_card more
      have total := Finset.card_le_card_sdiff_add_card (s := A) (t := M)
      change A.card ≤ focus.card+M.card at total
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(spec U).2,by omega⟩
    · intro u hu v hv eq
      exact (recover u (Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1)).symm.trans
        ((congrArg (fun X => X\M) eq).trans (recover v (Finset.mem_powerset.mp (Finset.mem_filter.mp hv).1)))
  have cover := (at_least_half Mᶜ focus inside).trans (Nat.mul_le_mul_left _ injs)
  have total := Finset.card_add_card_compl M
  calc
    2^(Fintype.card V) = 2^M.card*2^Mᶜ.card := by rw [←pow_add,total]
    _ ≤ 2^d*(2*(eligible c A d).card) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) small) cover
    _ = _ := by rw [pow_succ]; ring

end Paper7.NormalBarrier.WitnessSampling

#print axioms Paper7.NormalBarrier.WitnessSampling.good_fraction
