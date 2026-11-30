import Paper7.FinitePrecisionDigit

/-! P4: the periodic Newton calculus evaluates arbitrary nonnegative
representatives through the cyclic input word. Its coefficients are ordinary
finite differences with genuine wraparound at the word boundary. -/

namespace Paper7.FinitePrecision

open scoped BigOperators

def periodicSection (c p : ℕ) (z : Word c) : Word p := (z.val : Word p)

def atOrigin {p : ℕ} (n : ℕ) (f : ℕ → Word p) : Word p :=
  ∑ x ∈ Finset.range (n+1), (differenceWeight n x : Word p) * f x

theorem atOrigin_cyclic {c p : ℕ} (n : ℕ) (f : Word c → Word p) :
    atOrigin n (fun x => f (x : Word c)) = (fwdDiff (1 : Word c))^[n] f 0 := by
  simp only [atOrigin, fwdDiff_iter_eq_sum_shift, differenceWeight, nsmul_eq_mul,
    zsmul_eq_mul, zero_add, mul_one]

private theorem atOrigin_binomial (p n j : ℕ) :
    atOrigin n (fun x => (x.choose j : Word p)) = if n = j then 1 else 0 := by
  have h := fwdDiff_iter_choose_zero j n
  rw [fwdDiff_iter_eq_sum_shift] at h
  have hc := congrArg (fun a : ℤ => (a : Word p)) h
  by_cases he : n = j <;>
    simp only [atOrigin, differenceWeight, he, if_true, if_false, zsmul_eq_mul, nsmul_eq_mul,
      zero_add, mul_one, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one,
      Int.cast_zero, Int.cast_pow, Int.cast_neg] at hc ⊢ <;> exact hc

/-- Degree d means an actual finite binomial polynomial of degree at most d
on the whole periodic extension, including beyond its first representative list. -/
def NewtonDegreeLE {c p : ℕ} (d : ℕ) (f : Word c → Word p) : Prop :=
  ∃ b : ℕ → Word p, ∀ x : ℕ,
    ∑ j ∈ Finset.range (d+1), (x.choose j : Word p) * b j = f x

theorem extract_newton_word (p d n : ℕ) (b : ℕ → Word p) :
    atOrigin n (fun x => ∑ j ∈ Finset.range (d+1), (x.choose j : Word p) * b j) =
      if n ≤ d then b n else 0 := by
  simp only [atOrigin, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  change (∑ j ∈ Finset.range (d+1), atOrigin n (fun x => (x.choose j : Word p)) * b j) = _
  simp only [atOrigin_binomial, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_iff]

theorem degree_forces_cyclic_vanishing {c p d : ℕ} {f : Word c → Word p}
    (hf : NewtonDegreeLE d f) (n : ℕ) (hn : d < n) : (fwdDiff (1 : Word c))^[n] f 0 = 0 := by
  obtain ⟨b,hb⟩ := hf
  rw [← atOrigin_cyclic]
  rw [show (fun x : ℕ => f (x : Word c)) =
    (fun x : ℕ => ∑ j ∈ Finset.range (d+1), (x.choose j : Word p) * b j) from (funext hb).symm]
  rw [extract_newton_word, if_neg (not_le.mpr hn)]

theorem section_extra_bit_formula (c n : ℕ) :
    periodicSection c (c+1) (n : Word c) =
      (n : Word (c+1)) - ((2^c : ℕ) : Word (c+1)) * (n.choose (2^c) : Word (c+1)) := by
  have hd : n / 2^c ≡ n.choose (2^c) [MOD 2] := by
    have h := (choose_power_two_digit n c).symm
    rw [Nat.toNat_testBit] at h
    exact (Nat.mod_modEq _ _).symm.trans h
  have hmul := Nat.ModEq.mul_left' (2^c) hd
  have hr := hmul.add_left (n % 2^c)
  rw [Nat.mod_add_div] at hr
  have hw := (ZMod.natCast_eq_natCast_iff n (n % 2^c + 2^c*n.choose (2^c)) (2^(c+1))).mpr
    (by simpa only [pow_succ] using hr)
  simp only [Nat.cast_add, Nat.cast_mul] at hw
  rw [periodicSection, ZMod.val_natCast]
  exact eq_sub_iff_add_eq.mpr hw.symm

private def twoTerm (p m : ℕ) (j : ℕ) : Word p :=
  (if j = 1 then 1 else 0) - (if j = m then (m : Word p) else 0)

private theorem eval_twoTerm (p m : ℕ) (hm : 1 ≤ m) (x : ℕ) :
    ∑ j ∈ Finset.range (m+1), (x.choose j : Word p) * twoTerm p m j =
      x - (m : Word p) * (x.choose m : Word p) := by
  simp only [twoTerm, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff, hm, le_refl, if_true,
    Nat.choose_one_right, mul_comm]

/-- On the periodic first lift R_c → R_(c+1), the integer-valued Newton
degree is exactly 2^c. The displayed polynomial has only two terms. -/
theorem least_first_lift_degree (c : ℕ) (hc : 0 < c) :
    NewtonDegreeLE (2^c) (periodicSection c (c+1)) ∧
    ∀ d, NewtonDegreeLE d (periodicSection c (c+1)) → 2^c ≤ d := by
  let m := 2^c
  have hm : 1 < m := one_lt_pow₀ (by decide : 1 < 2) hc.ne'
  have hpres (x : ℕ) : ∑ j ∈ Finset.range (m+1), (x.choose j : Word (c+1)) * twoTerm (c+1) m j =
      periodicSection c (c+1) (x : Word c) :=
    (eval_twoTerm _ _ hm.le x).trans (section_extra_bit_formula c x).symm
  refine ⟨⟨_,hpres⟩, fun d hd => ?_⟩
  by_contra! hn
  have hv := degree_forces_cyclic_vanishing hd m hn
  rw [← atOrigin_cyclic, ← funext hpres, extract_newton_word, if_pos le_rfl] at hv
  have hnz : (m : Word (c+1)) ≠ 0 := by
    apply (ZMod.natCast_eq_zero_iff m (2^(c+1))).not.mpr
    exact Nat.not_dvd_of_pos_of_lt (Nat.zero_lt_of_lt hm) (by dsimp [m]; rw [pow_succ]; omega)
  exact hnz (by simpa [twoTerm, hm.ne'] using hv)

theorem section_below_width {c p : ℕ} (hp : p ≤ c) (n : ℕ) :
    periodicSection c p (n : Word c) = (n : Word p) := by
  rw [periodicSection, ZMod.val_natCast]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  exact (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow 2 hp)

/-- Input and output widths are positive, and the section projects when the
observation has no extra bits. Its exact periodic Newton degree is one. -/
theorem least_projected_section_degree {c p : ℕ} (hp : 0 < p) (hpc : p ≤ c) :
    NewtonDegreeLE 1 (periodicSection c p) ∧
    ∀ d, NewtonDegreeLE d (periodicSection c p) → 1 ≤ d := by
  let b (j : ℕ) : Word p := if j = 1 then 1 else 0
  have he (x : ℕ) : ∑ j ∈ Finset.range (1+1), (x.choose j : Word p)*b j =
      periodicSection c p (x : Word c) := by
    rw [section_below_width hpc]
    simp [b]
  refine ⟨⟨b,he⟩,fun d hd => ?_⟩
  by_contra! hn
  have hv := degree_forces_cyclic_vanishing hd 1 hn
  rw [← atOrigin_cyclic, ← funext he, extract_newton_word, if_pos le_rfl] at hv
  have hh : (1 : Word p) ≠ 0 := by
    have hlt : 1 < 2^p := one_lt_pow₀ (by decide : 1 < 2) hp.ne'
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_zero_iff 1 (2^p)).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) hlt)
  exact hh (by simpa [b] using hv)

#print axioms atOrigin_cyclic
#print axioms extract_newton_word
#print axioms degree_forces_cyclic_vanishing
#print axioms section_extra_bit_formula
#print axioms least_first_lift_degree
#print axioms least_projected_section_degree

end Paper7.FinitePrecision
