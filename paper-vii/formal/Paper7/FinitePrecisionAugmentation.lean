import Paper7.FinitePrecisionCyclic

/-! The augmentation operator on a binary cyclic group. The proof uses its
binomial recurrence as an operator on numerical tables. -/

namespace Paper7.FinitePrecision

open scoped BigOperators

theorem dyadic_row_odd (s j : ℕ) (hj : j < 2^s) : (2^s-1).choose j ≡ 1 [MOD 2] := by
  induction s generalizing j with
  | zero =>
    have : j=0 := by simp only [pow_zero] at hj; omega
    simp [this, Nat.ModEq]
  | succ s ih =>
    let h := 2^s
    have hh : 0 < h := by dsimp [h]; positivity
    have he : 2^(s+1)-1 = 2*(h-1)+1 := by dsimp [h] at *; rw [pow_succ]; omega
    have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2*(h-1)+1) (k := j)
    have hrem : (2*(h-1)+1)%2=1 := by omega
    have hdiv : (2*(h-1)+1)/2=h-1 := by omega
    have hjr : (1 : ℕ).choose (j%2)=1 := by
      have heq : j%2=0 ∨ j%2=1 := by omega
      rcases heq with heq|heq <;> simp [heq]
    have hj' : j/2 < 2^s := by rw [pow_succ] at hj; omega
    rw [he]
    exact hc.trans (by simpa only [hrem,hdiv,hjr,one_mul] using ih (j/2) hj')

theorem dyadic_choose_factorization (c j : ℕ) (hj : 0 < j) (hjm : j < 2^c) :
    ((2^c).choose j).factorization 2 + j.factorization 2 = c := by
  let m := 2^c
  have hm : 0 < m := by dsimp [m]; positivity
  have hodd := dyadic_row_odd c (j-1) (by omega)
  have hnot : ¬2 ∣ (m-1).choose (j-1) := by
    intro hd
    have hh := Nat.mod_eq_zero_of_dvd hd
    change (m-1).choose (j-1) % 2 = 1%2 at hodd
    omega
  have he := Nat.succ_mul_choose_eq (m-1) (j-1)
  simp only [Nat.succ_eq_add_one] at he
  rw [Nat.sub_one_add_one_eq_of_pos hm, Nat.sub_one_add_one_eq_of_pos hj] at he
  have hpos : (m-1).choose (j-1) ≠ 0 := by
    intro hz
    exact hnot (hz ▸ dvd_zero _)
  have hch : m.choose j ≠ 0 := Nat.choose_ne_zero hjm.le
  have hfac := congrArg (fun z : ℕ => z.factorization 2) he
  simp only [Nat.factorization_mul hm.ne' hpos, Nat.factorization_mul hch hj.ne', Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot,
    add_zero] at hfac
  simpa only [m, Nat.factorization_pow_self Nat.prime_two] using hfac.symm

private theorem valuation_lt_log_bound {k s : ℕ} (hk : 0 < k) (hs : k < 2^s) :
    k.factorization 2 < s := by
  by_contra! hc
  exact (not_le_of_gt hs) (Nat.le_of_dvd hk ((Nat.prime_two.pow_dvd_iff_le_factorization hk.ne').mpr hc))

theorem dyadic_choose_even (s j : ℕ) (hj : 0 < j) (hm : j < 2^(s+1)) :
    (2 : ℤ) ∣ ((2^(s+1)).choose j : ℤ) := by
  have hfac := dyadic_choose_factorization _ _ hj hm
  have hle := valuation_lt_log_bound hj hm
  have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hm.le)).mpr
    (show 1 ≤ ((2^(s+1)).choose j).factorization 2 by omega)
  exact_mod_cast (by simpa only [pow_one] using hd : 2 ∣ (2^(s+1)).choose j)

theorem dyadic_choose_four (s j : ℕ) (hj : 0 < j) (hm : j < 2^s) :
    (4 : ℤ) ∣ ((2^(s+1)).choose j : ℤ) := by
  have hl : j < 2^(s+1) := by rw [pow_succ]; omega
  have hfac := dyadic_choose_factorization _ _ hj hl
  have hle := valuation_lt_log_bound hj hm
  have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hl.le)).mpr
    (show 2 ≤ ((2^(s+1)).choose j).factorization 2 by omega)
  exact_mod_cast hd

theorem dyadic_choose_middle (s : ℕ) : ((2^(s+1)).choose (2^s) : ℤ) ≡ 2 [ZMOD 4] := by
  have hh : 0 < 2^s := by positivity
  have hl : 2^s < 2^(s+1) := by rw [pow_succ]; omega
  have hfac := dyadic_choose_factorization _ _ hh hl
  rw [Nat.factorization_pow_self Nat.prime_two] at hfac
  have hn : ¬ 4 ∣ ((2^(s+1)).choose (2^s)) := by
    change ¬ 2^2 ∣ _
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hl.le)]
    omega
  have hnz : ¬(4 : ℤ) ∣ ((2^(s+1)).choose (2^s) : ℤ) := by exact_mod_cast hn
  have hd := dyadic_choose_even s (2^s) hh hl
  change ((2^(s+1)).choose (2^s) : ℤ) % 4 = 2%4
  omega

def cyclicInt (m n : ℕ) (f : ZMod m → ℤ) (x : ZMod m) : ℤ :=
  (fwdDiff (1 : ZMod m))^[n] f x

/-- The monic augmentation relation on a genuine periodic function, with
the constant translation canceled and the top difference isolated. -/
theorem cyclic_recurrence (m : ℕ) (hm : 0 < m) (u : ℕ) (f : ZMod m → ℤ) (x : ZMod m) :
    cyclicInt m (u+m) f x = - ∑ j ∈ (Finset.range m).erase 0,
      (m.choose j : ℤ) * cyclicInt m (u+j) f x := by
  let g := (fwdDiff (1 : ZMod m))^[u] f
  have he := shift_eq_sum_fwdDiff_iter (1 : ZMod m) g m x
  have hg (j : ℕ) : (fwdDiff (1 : ZMod m))^[j] g x = cyclicInt m (u+j) f x := by
    change _ = (fwdDiff (1 : ZMod m))^[u+j] f x
    rw [Nat.add_comm u j, Function.iterate_add_apply]
  simp only [nsmul_eq_mul, ZMod.natCast_self, mul_one, add_zero, Finset.sum_range_succ,
    Nat.choose_self, Nat.cast_one, one_mul, hg] at he
  have hz := Finset.sum_erase_add (Finset.range m)
    (fun j => (m.choose j : ℤ)*cyclicInt m (u+j) f x) (Finset.mem_range.mpr hm)
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero] at hz
  change cyclicInt m u f x = _ at he
  omega

/-- At order n at least (b+1) times a half period, every integer-valued
cyclic table has every difference divisible by 2^b. -/
theorem cyclic_block_dvd (s n : ℕ) (f : ZMod (2^(s+1)) → ℤ) (x : ZMod (2^(s+1))) :
    ∀ b : ℕ, (b+1)*2^s ≤ n → (2 : ℤ)^b ∣ cyclicInt (2^(s+1)) n f x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hbn
    cases b with
    | zero => simp
    | succ b =>
      let h := 2^s
      let m := 2^(s+1)
      let u := n-m
      have hp : 0 < h := by dsimp [h]; positivity
      have hm : m = h+h := by dsimp [m,h]; rw [pow_succ]; omega
      have hbudget : b*h + (h+h) ≤ n := by
        simpa only [Nat.succ_eq_add_one, Nat.add_mul, one_mul, Nat.add_assoc] using hbn
      have hde : u+m=n := by dsimp [u]; omega
      have hbu : b*h ≤ u := by omega
      change (2 : ℤ)^(b+1) ∣ cyclicInt m n f x
      rw [← hde, cyclic_recurrence m (by omega : 0 < m) u f x, dvd_neg]
      apply Finset.dvd_sum
      intro j hj
      have hji := Finset.mem_erase.mp hj
      have hjp : 0 < j := Nat.pos_of_ne_zero hji.1
      have hjm := Finset.mem_range.mp hji.2
      have hjn : u+j < n := by omega
      have heven := dyadic_choose_even s j hjp hjm
      by_cases hhigh : h ≤ j
      · have hpow := ih (u+j) hjn b (by rw [Nat.add_mul,one_mul]; change b*h+h ≤ u+j; omega)
        rw [pow_succ, mul_comm ((2 : ℤ)^b)]
        exact mul_dvd_mul heven hpow
      · have hfour := dyadic_choose_four s j hjp (lt_of_not_ge hhigh)
        cases b with
        | zero =>
          simp only [zero_add,pow_one]
          exact dvd_mul_of_dvd_left heven _
        | succ b =>
          have hpow := ih (u+j) hjn b (by change (b+1)*h ≤ u+j; omega)
          rw [show (2 : ℤ)^(b+1+1) = 4*2^b by rw [pow_succ,pow_succ]; ring]
          exact mul_dvd_mul hfour hpow

#print axioms dyadic_row_odd
#print axioms dyadic_choose_factorization
#print axioms dyadic_choose_middle
#print axioms cyclic_recurrence
#print axioms cyclic_block_dvd

end Paper7.FinitePrecision
