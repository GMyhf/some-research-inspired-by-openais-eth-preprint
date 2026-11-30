import Paper7.NormalBarrierBalancedWitnessSelection
import Paper7.NormalBarrierBalancedWitnessQualified

/-! Simultaneous good buckets in the original cube. Quantification is over
one preselected finite family of arbitrary input permutations together
with degree-bounded nonzero ANF masks. The chosen small W serves all
of them. The prefixes, suffix addresses and surviving zero coordinates
are parts of the conclusion. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessSampling

open scoped BigOperators Classical
variable {V T : Type*} [DecidableEq V] [Fintype V] [Fintype T]

abbrev Parts (A : Finset V) := ↥A.powerset

def cut (A : Finset V) : Finset V ≃ Parts Aᶜ × Parts A where
  toFun X := (⟨X\A,Finset.mem_powerset.mpr (fun _ hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2)⟩,
    ⟨X∩A,Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
  invFun t := t.1.val ∪ t.2.val
  left_inv X := Finset.sdiff_union_inter X A
  right_inv := by
    rintro ⟨⟨p,hp⟩,⟨s,hs⟩⟩
    apply Prod.ext <;> apply Subtype.ext
    · ext i
      have off (h : i∈p) : i∉A := Finset.mem_compl.mp ((Finset.mem_powerset.mp hp) h)
      have on (h : i∈s) : i∈A := (Finset.mem_powerset.mp hs) h
      simp only [Finset.mem_sdiff,Finset.mem_union]; tauto
    · ext i
      have off (h : i∈p) : i∉A := Finset.mem_compl.mp ((Finset.mem_powerset.mp hp) h)
      have on (h : i∈s) : i∈A := (Finset.mem_powerset.mp hs) h
      simp only [Finset.mem_inter,Finset.mem_union]; tauto

def suffixes (c : Finset V → ZMod 2) (A : Finset V) (d : ℕ) (j : Parts Aᶜ) :=
  Finset.univ.filter (fun k : Parts A => (cut A).symm (j,k) ∈ eligible c A d)

theorem total_suffixes (c : Finset V → ZMod 2) (A : Finset V) (d : ℕ) :
    (∑ j : Parts Aᶜ,(suffixes c A d j).card) = (eligible c A d).card := by
  classical
  change (∑ j : Parts Aᶜ,(Finset.univ.filter (fun k : Parts A => (cut A).symm (j,k) ∈ eligible c A d)).card) = _
  simp only [Finset.card_filter]
  rw [←Fintype.sum_prod_type (fun t => if (cut A).symm t ∈ eligible c A d then 1 else 0)]
  rw [(cut A).symm.sum_comp (fun x => if x ∈ eligible c A d then 1 else 0)]
  simp

/-- The same W, with at most one point per bucket on average, has a
qualified singly occupied bucket for every combination of relabeling
and nonzero quadratic mask. No permutation is selected after W. -/
theorem one_list_family (A : Finset V) (layouts : T→Equiv.Perm (Finset V))
    (mask : T→Finset V→ZMod 2) (d : T → ℕ) (atMost : ∀ t, d t≤2)
    (degree : ∀ t, degreeAtMost (d t) (mask t)) (nz : ∀ t, ∃ X, anf (mask t) X ≠ 0)
    (room : (Fintype.card T : ℝ)*Real.exp (-(2:ℝ)^(Aᶜ.card)/32) < 1/2) :
    ∃ W : Finset (Finset V), W.card ≤ 2^(Aᶜ.card) ∧
      ∀ t, ∃ j ⊆ Aᶜ, ∃ s ⊆ A, anf (mask t) (j∪s)≠0 ∧
        A.card-d t ≤ 2*(A.card-s.card) ∧ ∀ k ⊆ A, (layouts t).symm (j∪k) ∈ W ↔ k=s := by
  let e := fun t => (layouts t).trans (cut A)
  let G := fun t => suffixes (mask t) A (d t)
  have jp : Nonempty (Parts Aᶜ) := ⟨⟨∅,Finset.empty_mem_powerset _⟩⟩
  have sp : Nonempty (Parts A) := ⟨⟨∅,Finset.empty_mem_powerset _⟩⟩
  have total : Fintype.card (Finset V) = Fintype.card (Parts Aᶜ) * Fintype.card (Parts A) := by
    rw [←Fintype.card_prod,Fintype.card_congr (cut A)]
  have cap (t : T) : (Fintype.card (Parts Aᶜ):ℝ)*Fintype.card (Parts A)/8 ≤
      ∑ j : Parts Aᶜ, ((G t j).card:ℝ) := by
    have count := good_fraction (mask t) A (d t) (degree t) (nz t)
    have small : 2^(d t+1) ≤ 8 := by
      apply (Nat.pow_le_pow_right (by decide : 0<2) (show d t+1≤3 by have := atMost t; omega)).trans (by decide)
    have raw : Fintype.card (Finset V) ≤ 8*(eligible (mask t) A (d t)).card := by
      simpa only [Fintype.card_finset] using count.trans (Nat.mul_le_mul_right _ small)
    rw [total,←total_suffixes] at raw
    have lifted : (Fintype.card (Parts Aᶜ):ℝ)*Fintype.card (Parts A) ≤
        8*(∑ j : Parts Aᶜ,((G t j).card:ℝ)) := by exact_mod_cast raw
    linarith
  have room' : (Fintype.card T : ℝ)*Real.exp (-(Fintype.card (Parts Aᶜ):ℝ)/32) < 1/2 := by
    simpa only [Fintype.card_coe,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat] using room
  obtain ⟨W,size,works⟩ := simultaneous e G total cap room'
  refine ⟨W, by simpa only [Fintype.card_coe,Finset.card_powerset] using size,?_⟩
  intro t
  obtain ⟨j,s,qual,one⟩ := works t
  have pj := Finset.mem_powerset.mp j.property
  have sk := Finset.mem_powerset.mp s.property
  obtain ⟨alive,suffix⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp qual).2).2
  change anf (mask t) (j.val∪s.val) ≠ 0 at alive
  change A.card-d t ≤ 2*(A\(j.val∪s.val)).card at suffix
  have diff : A\(j.val∪s.val)=A\s.val := by
    ext i
    have hp (hi : i∈j.val) : i∉A := Finset.mem_compl.mp (pj hi)
    simp only [Finset.mem_sdiff,Finset.mem_union]; tauto
  rw [diff, Finset.card_sdiff_of_subset sk] at suffix
  refine ⟨j.val,pj,s.val,sk,alive,suffix,?_⟩
  intro k inside
  exact (one ⟨k,Finset.mem_powerset.mpr inside⟩).trans Subtype.ext_iff


theorem one_list (A : Finset V) (layouts : T→Equiv.Perm (Finset V))
    (mask : T→Finset V→ZMod 2) (d : ℕ) (atMost : d≤2)
    (degree : ∀ t, degreeAtMost d (mask t)) (nz : ∀ t, ∃ X, anf (mask t) X ≠ 0)
    (room : (Fintype.card T : ℝ)*Real.exp (-(2:ℝ)^(Aᶜ.card)/32) < 1/2) :
    ∃ W : Finset (Finset V), W.card ≤ 2^(Aᶜ.card) ∧
      ∀ t, ∃ j ⊆ Aᶜ, ∃ s ⊆ A, anf (mask t) (j∪s)≠0 ∧
        A.card-d ≤ 2*(A.card-s.card) ∧ ∀ k ⊆ A, (layouts t).symm (j∪k) ∈ W ↔ k=s := by
  exact one_list_family A layouts mask (fun _ => d) (fun _ => atMost) degree nz room

end Paper7.NormalBarrier.WitnessSampling

#print axioms Paper7.NormalBarrier.WitnessSampling.one_list
