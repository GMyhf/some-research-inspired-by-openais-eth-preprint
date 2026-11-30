import Paper7.FinitePrecisionCyclicPeak

/-! Exact cyclic order at every index and exact Newton degree of the numeric
section at all greater observation widths. -/

namespace Paper7.FinitePrecision

open scoped BigOperators

def cyclicLoss (s n : ℕ) : ℕ := n/2^s-1

theorem cyclic_dvd_at_order (s n : ℕ) (f : ZMod (2^(s+1)) → ℤ) (x : ZMod (2^(s+1))) :
    (2 : ℤ)^(cyclicLoss s n) ∣ cyclicInt (2^(s+1)) n f x := by
  by_cases hq : n/2^s = 0
  · simp [cyclicLoss,hq]
  · apply cyclic_block_dvd
    rw [cyclicLoss,Nat.sub_one_add_one_eq_of_pos (Nat.pos_of_ne_zero hq)]
    exact Nat.div_mul_le_self _ _

theorem order_le_peak (s n : ℕ) : n ≤ peak s (cyclicLoss s n) := by
  have hp : 0 < 2^s := by positivity
  have hlt : n < (n/2^s+1)*2^s := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hle : n/2^s+1 ≤ cyclicLoss s n+2 := by unfold cyclicLoss; omega
  have hh := Nat.mul_le_mul_right (2^s) hle
  unfold peak
  omega

theorem cyclic_divisibility_refines (m q : ℕ) (f : ZMod m → ℤ) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ x, (2:ℤ)^q ∣ cyclicInt m a f x) : ∀ x, (2:ℤ)^q ∣ cyclicInt m b f x := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b _ ih =>
    intro x
    simpa only [cyclicInt, Function.iterate_succ_apply', fwdDiff] using dvd_sub (ih (x+1)) (ih x)

theorem peak_indicator_nondvd (s b : ℕ) (r x : ZMod (2^(s+1))) :
    ¬(2:ℤ)^(b+1) ∣ cyclicInt (2^(s+1)) (peak s b) (pointTable r) x := by
  intro hd
  have hz := (peak_indicator s b r x).symm.trans hd.modEq_zero_int
  have h := Int.modEq_zero_iff_dvd.mp hz
  have hmul : (2:ℤ)^b * 2 ∣ 2^b * 1 := by simpa only [pow_succ, mul_one] using h
  have hbad := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^b ≠ 0)).mp hmul
  norm_num at hbad

/-- For each order some point on the group attains the exact valuation even
for a single Boolean point indicator. Translation moves it to the origin. -/
theorem some_indicator_nondvd (s n : ℕ) (r : ZMod (2^(s+1))) :
    ∃ x, ¬(2:ℤ)^(cyclicLoss s n+1) ∣ cyclicInt (2^(s+1)) n (pointTable r) x := by
  classical
  by_contra! h
  exact peak_indicator_nondvd s (cyclicLoss s n) r 0
    (cyclic_divisibility_refines _ _ _ (order_le_peak _ _) h 0)

theorem boolean_order_witness (s n : ℕ) :
    ∃ f : ZMod (2^(s+1)) → ℤ, (∀ x, f x=0 ∨ f x=1) ∧
      ¬(2:ℤ)^(cyclicLoss s n+1) ∣ cyclicInt (2^(s+1)) n f 0 := by
  obtain ⟨x,hx⟩ := some_indicator_nondvd s n 0
  refine ⟨fun y => pointTable 0 (y+x), fun y => ?_, ?_⟩
  · by_cases hz : y+x=0 <;> simp [pointTable,hz]
  · simpa only [cyclicInt, fwdDiff_iter_comp_add, zero_add] using hx

theorem cyclic_word_cast {c p : ℕ} (f : Word c → ℤ) (n : ℕ) (x : Word c) :
    (cyclicInt (2^c) n f x : Word p) =
      (fwdDiff (1 : Word c))^[n] (fun z => (f z : Word p)) x := by
  simp only [cyclicInt, fwdDiff_iter_eq_sum_shift, zsmul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]

theorem newtonDegree_of_vanishing {c p d : ℕ} (f : Word c → Word p)
    (hv : ∀ n, d < n → (fwdDiff (1 : Word c))^[n] f 0 = 0) : NewtonDegreeLE d f := by
  let b := fun k => (fwdDiff (1 : Word c))^[k] f 0
  refine ⟨b,fun x => ?_⟩
  have hg := shift_eq_sum_fwdDiff_iter (1 : Word c) f x 0
  simp only [nsmul_eq_mul,mul_one,zero_add] at hg
  rw [hg]
  by_cases hd : d ≤ x
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd))
    intro i _ h
    simp only [Finset.mem_range, Nat.lt_succ_iff, not_le] at h
    simp only [b,hv i h,mul_zero]
  · symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_of_not_ge hd)))
    intro i _ h
    simp only [Finset.mem_range, Nat.lt_succ_iff, not_le] at h
    simp only [Nat.choose_eq_zero_of_lt h, Nat.cast_zero,zero_mul]

private def lastPoint (m : ℕ) : ZMod m := ((m-1 : ℕ) : ZMod m)

private theorem forward_raw {m : ℕ} (hm : 1 < m) (x : ZMod m) :
    fwdDiff (1 : ZMod m) (fun z => (z.val : ℤ)) x =
      1-(m : ℤ)*pointTable (lastPoint m) x := by
  haveI : NeZero m := ⟨by omega⟩
  have hlt := ZMod.val_lt x
  have hlast : (lastPoint m).val = m-1 := ZMod.val_natCast_of_lt (by omega)
  have hx : x = lastPoint m ↔ x.val = m-1 := by
    rw [← hlast]
    exact (ZMod.val_injective m).eq_iff.symm
  simp only [fwdDiff, pointTable, hx, ZMod.val_add, ZMod.val_one'' (by omega : m ≠ 1)]
  by_cases he : x.val=m-1
  · rw [if_pos he,show x.val+1=m by omega,Nat.mod_self]
    omega
  · rw [if_neg he,Nat.mod_eq_of_lt (by omega : x.val+1<m)]
    push_cast
    ring

private theorem cyclicInt_succ (m n : ℕ) (f : ZMod m → ℤ) (x : ZMod m) :
    cyclicInt m (n+1) f x = cyclicInt m n f (x+1)-cyclicInt m n f x :=
  by simp only [cyclicInt, Function.iterate_succ_apply', fwdDiff]

theorem section_difference {m : ℕ} (hm : 1 < m) (n : ℕ) (x : ZMod m) :
    cyclicInt m (n+2) (fun z => (z.val : ℤ)) x =
      -(m : ℤ)*cyclicInt m (n+1) (pointTable (lastPoint m)) x := by
  induction n generalizing x with
  | zero =>
    have h1 (y : ZMod m) : cyclicInt m 1 (fun z => (z.val : ℤ)) y =
        1 - (m : ℤ)*pointTable (lastPoint m) y := forward_raw hm y
    change cyclicInt m (1+1) _ x = -(m:ℤ)*cyclicInt m (0+1) _ x
    rw [cyclicInt_succ m 1, h1, h1, cyclicInt_succ m 0]
    simp only [cyclicInt, Function.iterate_zero_apply]
    ring
  | succ n ih =>
    rw [cyclicInt_succ m (n+2), ih,ih,cyclicInt_succ m (n+1)]
    ring

private theorem first_nontrivial_period (s : ℕ) : 1 < 2^(s+1) :=
  one_lt_pow₀ (by decide : 1 < 2) (by omega)

private theorem peak_length (s b : ℕ) : peak s b+1 = (b+2)*2^s := by
  unfold peak
  have h : 0 < (b+2)*2^s := by positivity
  omega

/-- For every positive input width c=s+1 and output p=c+b+1, the exact
periodic Newton degree of the least-representative section is
2^s*(b+2), equivalently 2^(c-1)*(p-c+1). -/
theorem least_higher_section_degree (s b : ℕ) :
    NewtonDegreeLE ((b+2)*2^s) (periodicSection (s+1) ((s+1)+(b+1))) ∧
    ∀ d, NewtonDegreeLE d (periodicSection (s+1) ((s+1)+(b+1))) → (b+2)*2^s ≤ d := by
  let m := 2^(s+1)
  let p := (s+1)+(b+1)
  let raw (z : ZMod m) : ℤ := z.val
  have hm : 1 < m := first_nontrivial_period _
  have hg (x : ZMod m) : (raw x : Word p) = periodicSection (s+1) p x := by
    simp only [raw,periodicSection,Int.cast_natCast]
  have ht : 2 ≤ (b+2)*2^s := by
    have hh : 1 ≤ 2^s := Nat.succ_le_of_lt (by positivity : 0 < 2^s)
    simpa only [Nat.mul_one] using (Nat.mul_le_mul (show 2 ≤ b+2 by omega) hh)
  constructor
  · apply newtonDegree_of_vanishing
    intro n hn
    obtain ⟨q,hq⟩ : ∃ q, n=q+2 := ⟨n-2,by omega⟩
    rw [← funext hg, ← cyclic_word_cast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hv := cyclic_block_dvd s (q+1) (pointTable (lastPoint m)) 0 (b+1) (by rw [show b+1+1=b+2 by omega]; omega)
    have hraw : cyclicInt m n raw 0 = -(m:ℤ)*cyclicInt m (q+1) (pointTable (lastPoint m)) 0 := by
      rw [hq]; exact section_difference hm _ _
    rw [hraw,neg_mul,dvd_neg]
    change ((2^((s+1)+(b+1)) : ℕ) : ℤ) ∣ (2^(s+1) : ℕ)*_
    rw [pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    apply mul_dvd_mul_left
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hv
  · intro d hd
    by_contra! hn
    have hv := degree_forces_cyclic_vanishing hd ((b+2)*2^s) hn
    rw [← funext hg, ← cyclic_word_cast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hv
    obtain ⟨q,hq⟩ : ∃ q, peak s b = q+1 := ⟨peak s b-1, by have := peak_length s b; omega⟩
    have ht' : (b+2)*2^s=q+2 := by have := peak_length s b; omega
    rw [ht',show cyclicInt m (q+2) raw 0 =
      -(m : ℤ)*cyclicInt m (q+1) (pointTable (lastPoint m)) 0 from section_difference hm _ _,
      neg_mul,dvd_neg, ← hq] at hv
    apply peak_indicator_nondvd s b (lastPoint m) 0
    change ((2^((s+1)+(b+1)) : ℕ) : ℤ) ∣ (2^(s+1) : ℕ)*_ at hv
    rw [pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      mul_dvd_mul_iff_left (by positivity : (2:ℤ)^(s+1) ≠ 0)] at hv
    exact_mod_cast hv

#print axioms cyclic_dvd_at_order
#print axioms boolean_order_witness
#print axioms newtonDegree_of_vanishing
#print axioms section_difference
#print axioms least_higher_section_degree

end Paper7.FinitePrecision
