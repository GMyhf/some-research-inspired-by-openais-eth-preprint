import Paper7.SampleCurvePrice
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-! Select actual sample nodes by the valuation of their distance from m,
and count dyadic neighbours of every measured node. -/

namespace Paper7.SampleCurve

open Finset
open scoped BigOperators

private theorem top_set (U : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) (h : k ≤ U.card) :
    ∃ T ⊆ U, T.card=k ∧ ∀x ∈ T, ∀y ∈ U, y ∉ T → f y ≤ f x := by
  classical
  induction k with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ k ih =>
    obtain ⟨T,hT,hk,ht⟩ := ih (by omega)
    have hne : (U \ T).Nonempty := by
      apply sdiff_nonempty.mpr
      intro e
      have := card_le_card e
      omega
    obtain ⟨a,ha,hmax⟩ := (U \ T).exists_max_image f hne
    obtain ⟨hau,hat⟩ := mem_sdiff.mp ha
    refine ⟨insert a T,insert_subset hau hT,by rw [card_insert_of_notMem hat,hk],?_⟩
    intro x hx y hy hyt
    have hyt' : y ∉ T := fun hh => hyt (mem_insert_of_mem hh)
    rcases mem_insert.mp hx with rfl|hx
    · exact hmax y (mem_sdiff.mpr ⟨hy,hyt'⟩)
    · exact ht x hx y hy hyt'

private theorem threshold {T U : Finset ℕ} {f : ℕ → ℕ} (hT : T ⊆ U)
    (top : ∀x ∈ T, ∀y ∈ U, y ∉ T → f y ≤ f x) (v : ℕ) :
    (T.filter fun x => v ≤ f x).card = min T.card (U.filter fun x => v ≤ f x).card := by
  classical
  have hsub := card_le_card (filter_subset_filter (fun x => v ≤ f x) hT)
  by_cases h : ∀x ∈ T, v ≤ f x
  · rw [filter_true_of_mem h] at hsub ⊢
    exact (min_eq_left hsub).symm
  · push_neg at h
    obtain ⟨x,hx,hfx⟩ := h
    have he : T.filter (fun y => v ≤ f y) = U.filter (fun y => v ≤ f y) := by
      apply Subset.antisymm (filter_subset_filter _ hT)
      intro y hy
      obtain ⟨hyu,hyv⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨?_,hyv⟩
      by_contra hyt
      exact (not_le.mpr hfx) (hyv.trans (top x hx y hyu hyt))
    rw [← he,min_eq_right (card_filter_le _ _)]

private theorem endpoint_count (m q : ℕ) :
    ((range m).filter fun y => q ∣ m-y).card = m/q := by
  have eqc (p : ℕ → Prop) [DecidablePred p] : ((range m).filter p).card =
      ∑ i ∈ range m, if p i then (1:ℕ) else 0 := by simp
  rw [← Nat.card_multiples m q, eqc,eqc]
  rw [← Finset.sum_range_reflect (fun i => if q ∣ i+1 then (1:ℕ) else 0) m]
  apply sum_congr rfl
  intro i hi
  have : m-1-i+1=m-i := by have := mem_range.mp hi;omega
  rw [this]

/-- For each threshold the chosen k distances contain as many divisible
differences as are possible in the entire interval. -/
theorem extremal_nodes {m k : ℕ} (hk : k ≤ m) :
    ∃ T ⊆ range m, T.card=k ∧ ∀ v : ℕ, (T.filter fun x => 2^v ∣ m-x).card = min k (m/2^v) := by
  classical
  let f (x : ℕ) := (m-x).factorization 2
  obtain ⟨T,htu,ht,top⟩ := top_set (range m) f k (by simpa using hk)
  refine ⟨T,htu,ht,fun v => ?_⟩
  have cmp {S : Finset ℕ} (hs : S ⊆ range m) :
      S.filter (fun x => v ≤ f x) = S.filter (fun x => 2^v ∣ m-x) := by
    apply filter_congr
    intro x hx
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by have := mem_range.mp (hs hx);omega)).symm
  have e := threshold htu top v
  rwa [cmp htu,cmp (Subset.refl _),ht,endpoint_count] at e

/-- Positive differences are recorded as a natural absolute value without truncation. -/
def gap (x y : ℕ) : ℕ := ((x:ℤ)-(y:ℤ)).natAbs

private theorem gap_dvd (q x y : ℕ) : q ∣ gap x y ↔ x % q = y % q := by
  rw [show (x%q=y%q) ↔ x ≡ y [MOD q] from Iff.rfl,Nat.modEq_iff_dvd]
  unfold gap
  rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs,show ((x:ℤ)-(y:ℤ)) = -((y:ℤ)-(x:ℤ)) by ring,dvd_neg]

/-- Inside [0,m] a residue class contributes at most floor(m/q) further nodes. -/
theorem neighbors {S : Finset ℕ} {x m q : ℕ} (xS : x ∈ S) (bounded : ∀y ∈ S, y ≤ m) :
    ((S.erase x).filter fun y => q ∣ gap x y).card ≤ m/q := by
  classical
  let A := S.filter fun y => x%q = y%q
  have xm : x ∈ A := mem_filter.mpr ⟨xS,rfl⟩
  have he : (S.erase x).filter (fun y => q ∣ gap x y) = A.erase x := by
    ext y;simp only [A,mem_filter,mem_erase,gap_dvd];tauto
  have cr : A.card ≤ (range (m/q+1)).card := by
    apply card_le_card_of_injOn (fun y => y/q)
    · intro y hy
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (bounded _ (mem_filter.mp hy).1)))
    · intro y hy z hz eq'
      have e : y%q=z%q := (mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2
      change y/q=z/q at eq'
      rw [← Nat.mod_add_div y q,← Nat.mod_add_div z q,e,eq']
  rw [he,card_erase_of_mem xm]
  simp only [card_range] at cr
  exact Nat.sub_le_iff_le_add.mpr cr

end Paper7.SampleCurve
