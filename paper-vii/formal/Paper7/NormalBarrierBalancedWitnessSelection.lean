import Paper7.NormalBarrierBalancedWitnessSampling

/-! A single finite witness list with one suitably isolated point for
each relabeling, including families with different good suffixes at each
prefix. Independent thinning keeps the list size under the bucket count. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessSampling

open Records
open scoped BigOperators Classical

variable {I J S T : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype S] [DecidableEq S] [Fintype T]

def chosen (x : I→Bool) := Finset.univ.filter (fun i => x i = false)

theorem mean_chosen (p : ℝ) :
    (∑ x : I→Bool, mu p x * ((chosen x).card : ℝ)) = (Fintype.card I : ℝ)*p := by
  have localMass (i : I) : mass (mu p) (fun x : I→Bool => x i = false) = p := by
    simpa [coin] using (fixed p ({i} : Finset I) false)
  have count (x : I→Bool) : ((chosen x).card : ℝ) = ∑ i : I, ind (x i=false) := by
    simp only [chosen,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,ind]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x i=false <;> simp [h]
  simp_rw [count,Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ i : I,mass (mu p) (fun x : I→Bool => x i=false)) = _
  simp [localMass]

private theorem large_mass (p : ℝ) (h0 : 0≤p) (h1 : p≤1) (t : ℕ) :
    (t:ℝ)*mass (mu p) (fun x : I→Bool => t < (chosen x).card) ≤ (Fintype.card I : ℝ)*p := by
  rw [←mean_chosen, mass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have point : (t:ℝ)*ind (t < (chosen x).card) ≤ (chosen x).card := by
    by_cases h : t < (chosen x).card
    · simp [ind,h]; exact_mod_cast h.le
    · simp [ind,h]
  calc
    _ = mu p x * ((t:ℝ)*ind (t<(chosen x).card)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left point (mu_nonneg h0 h1 x)

/-- The bound is on all chosen original points. The same list serves
every layout in T and every prescribed array of qualified suffixes. -/
theorem simultaneous [Nonempty J] [Nonempty S]
    (layouts : T→I ≃ J×S) (G : T→J→Finset S)
    (total : Fintype.card I = Fintype.card J * Fintype.card S)
    (qualified : ∀ t, (Fintype.card J:ℝ)*Fintype.card S/8 ≤ ∑ j, ((G t j).card:ℝ))
    (room : (Fintype.card T:ℝ)*Real.exp (-(Fintype.card J:ℝ)/32) < 1/2) :
    ∃ W : Finset I, W.card ≤ Fintype.card J ∧
      ∀ t, ∃ j, ∃ s ∈ G t j, ∀ k, (layouts t).symm (j,k) ∈ W ↔ k=s := by
  classical
  let p := chance S
  have s0 : (0:ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have j0 : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  have h0 : 0 < p := by dsimp [p,chance]; positivity
  have h1 : p ≤ 1 := by
    have c : (1:ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
    dsimp [p,chance]; rw [inv_le_one₀ (by positivity)]; linarith
  let miss (t : T) (x : I→Bool) := ∀ j, ¬isolated (G t j) (split (layouts t) x j)
  let over (x : I→Bool) := Fintype.card J < (chosen x).card
  have probLarge : mass (mu p) over ≤ 1/2 := by
    have h := large_mass (I := I) p h0.le h1 (Fintype.card J)
    have mean : (Fintype.card I:ℝ)*p = (Fintype.card J:ℝ)*(1/2) := by
      rw [total,Nat.cast_mul]
      dsimp [p,chance]
      field_simp
    rw [mean] at h
    exact (mul_le_mul_iff_right₀ j0).mp h
  have probMiss (t : T) : mass (mu p) (miss t) ≤ Real.exp (-(Fintype.card J:ℝ)/32) := by
    apply (no_bucket_bound (layouts t) (G t)).trans
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [qualified t]
  let bad (q : Option T) : (I→Bool)→Prop :=
    match q with | none => over | some t => miss t
  have existsGood : ∃ x : I→Bool, ¬over x ∧ ∀ t, ¬miss t x := by
    by_contra! fail
    have cover : ∀ x : I→Bool, True → ∃ q : Option T, bad q x := by
      intro x _
      by_cases high : over x
      · exact ⟨none,high⟩
      · obtain ⟨t,condition⟩ := fail x high
        exact ⟨some t,condition⟩
    have must := mass_cover (w := mu p) (mu_nonneg h0.le h1) cover
    have one : mass (mu p) (fun _ : I→Bool => True) = 1 := by simp [mass,ind,prob_all]
    rw [one,Fintype.sum_option] at must
    change 1 ≤ mass (mu p) over + ∑ t : T,mass (mu p) (miss t) at must
    have bound := Finset.sum_le_sum (fun t (_ : t ∈ (Finset.univ : Finset T)) => probMiss t)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
    linarith only [room,must,probLarge,bound]
  obtain ⟨x,small,all⟩ := existsGood
  refine ⟨chosen x, Nat.le_of_not_gt small, ?_⟩
  intro t
  obtain ⟨j,hj⟩ := not_forall.mp (all t)
  obtain ⟨s,good,coordinate⟩ := not_not.mp hj
  refine ⟨j,s,good,?_⟩
  intro k
  have atK := congrFun coordinate k
  change x ((layouts t).symm (j,k)) = decide (k≠s) at atK
  simp [chosen,atK]

end Paper7.NormalBarrier.WitnessSampling

#print axioms Paper7.NormalBarrier.WitnessSampling.mean_chosen
#print axioms Paper7.NormalBarrier.WitnessSampling.simultaneous
