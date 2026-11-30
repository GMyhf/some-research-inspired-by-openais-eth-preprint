import Paper7.FinitePrecisionAugmentation

/-! Sharpness of every univariate cyclic difference order by measuring a
point indicator at the top of its valuation block. -/

namespace Paper7.FinitePrecision

open scoped BigOperators

def pointTable {m : ℕ} (r x : ZMod m) : ℤ := if x = r then 1 else 0

def peak (s b : ℕ) : ℕ := (b+2)*2^s-1

private theorem signed_all_odd (s j : ℕ) (hj : j < 2^s) :
    differenceWeight (2^s-1) j ≡ 1 [ZMOD 2] := by
  have hb : (-1:ℤ) ≡ 1 [ZMOD 2] := by decide
  have hc : ((2^s-1).choose j : ℤ) ≡ 1 [ZMOD 2] := by
    exact_mod_cast Int.natCast_modEq_iff.mpr (dyadic_row_odd s j hj)
  simpa only [differenceWeight, one_pow, one_mul] using (hb.pow (2^s-1-j)).mul hc

theorem complete_period_indicator (s : ℕ) (r x : ZMod (2^s)) :
    cyclicInt (2^s) (2^s-1) (pointTable r) x ≡ 1 [ZMOD 2] := by
  let m := 2^s
  have hm : 0 < m := by dsimp [m]; positivity
  let j0 := (r-x).val
  have hj0 : j0 < m := ZMod.val_lt _
  have he (j : ℕ) (hj : j < m) : x+(j : ZMod m)=r ↔ j=j0 := by
    constructor
    · intro h
      have h' : (j : ZMod m) = r-x := eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using h)
      simpa only [ZMod.val_natCast_of_lt hj] using congrArg ZMod.val h'
    · rintro rfl
      change x+((r-x).val : ZMod m)=r
      rw [ZMod.natCast_zmod_val]
      abel
  change cyclicInt m (m-1) _ x ≡ 1 [ZMOD 2]
  simp only [cyclicInt, fwdDiff_iter_eq_sum_shift, nsmul_eq_mul, zsmul_eq_mul, mul_one,
    Nat.sub_one_add_one_eq_of_pos hm, Int.cast_id]
  have heval : (∑ j ∈ Finset.range m,
      ((-1 : ℤ)^(m-1-j) * (m-1).choose j) * pointTable r (x+(j : ZMod m))) =
      differenceWeight (m-1) j0 := by
    calc
      _ = ∑ j ∈ Finset.range m, if j = j0 then differenceWeight (m-1) j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [pointTable, he j (Finset.mem_range.mp hj), mul_ite, mul_one, mul_zero,
          differenceWeight]
      _ = _ := by simp [Finset.mem_range.mpr hj0]
  rw [heval]
  exact signed_all_odd _ _ hj0

private theorem middle_product (b : ℕ) (c d : ℤ) (hc : c ≡ 2 [ZMOD 4])
    (hd : d ≡ 2^b [ZMOD (2:ℤ)^(b+1)]) :
    -(c*d) ≡ 2^(b+1) [ZMOD (2:ℤ)^(b+2)] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp hc.symm
  obtain ⟨l,hl⟩ := Int.modEq_iff_add_fac.mp hd.symm
  apply Int.ModEq.symm
  apply Int.modEq_iff_add_fac.mpr
  refine ⟨-1-k-l-2*k*l,?_⟩
  rw [hk,hl,pow_add (2:ℤ) b 2,pow_succ (2:ℤ) b]
  ring

/-- At the top of every valuation block the cyclic difference of any point
indicator equals 2^b times an odd integer at every point. -/
theorem peak_indicator (s b : ℕ) (r x : ZMod (2^(s+1))) :
    cyclicInt (2^(s+1)) (peak s b) (pointTable r) x ≡ 2^b [ZMOD (2:ℤ)^(b+1)] := by
  let h := 2^s
  let m := 2^(s+1)
  have hp : 0 < h := by dsimp [h]; positivity
  have hm : m=h+h := by dsimp [m,h]; rw [pow_succ]; omega
  induction b with
  | zero =>
    have ht : peak s 0 = m-1 := by simp only [peak, zero_add]; change 2*h-1 = m-1; omega
    simpa only [ht, pow_zero,zero_add,pow_one] using complete_period_indicator (s+1) r x
  | succ b ih =>
    let u := (b+1)*h-1
    have hprod : (b+1)*h = b*h+h := by rw [Nat.add_mul,one_mul]
    have hbase : 0 < (b+1)*h := Nat.mul_pos (by omega) hp
    have hu : u+1 = (b+1)*h := by dsimp [u]; omega
    have hn : peak s (b+1) = u+m := by
      change (b+1+2)*h-1 = u+m
      rw [Nat.add_mul (b+1) 2 h]
      omega
    have hprev : u+h=peak s b := by
      change u+h=(b+2)*h-1
      rw [Nat.add_mul b 2 h]
      omega
    let S := (Finset.range m).erase 0
    let t (j : ℕ) := (m.choose j : ℤ)*cyclicInt m (u+j) (pointTable r) x
    have hmid : h ∈ S := Finset.mem_erase.mpr ⟨hp.ne', Finset.mem_range.mpr (by omega)⟩
    have hd : (2:ℤ)^(b+2) ∣ ∑ j ∈ S.erase h, t j := by
      apply Finset.dvd_sum
      intro j hj
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      obtain ⟨hne0,hjm⟩ := Finset.mem_erase.mp hj
      have hjp := Nat.pos_of_ne_zero hne0
      have hjm := Finset.mem_range.mp hjm
      by_cases hlow : j < h
      · have hc := dyadic_choose_four s j hjp hlow
        have hval := cyclic_block_dvd s (u+j) (pointTable r) x b (by change (b+1)*h ≤ u+j; omega)
        rw [show (2:ℤ)^(b+2) = 4*2^b by rw [pow_add]; ring]
        exact mul_dvd_mul hc hval
      · have hhigh : h < j := by omega
        have hc := dyadic_choose_even s j hjp hjm
        have hval := cyclic_block_dvd s (u+j) (pointTable r) x (b+1)
          (by change (b+1+1)*h ≤ u+j; rw [Nat.add_mul (b+1) 1 h,one_mul]; omega)
        rw [show (2:ℤ)^(b+2) = 2*2^(b+1) by rw [pow_succ (2:ℤ) (b+1)]; ring]
        exact mul_dvd_mul hc hval
    have hsum := Finset.sum_erase_add S t hmid
    have hc : cyclicInt m (peak s (b+1)) (pointTable r) x ≡ - t h [ZMOD (2:ℤ)^(b+2)] := by
      rw [hn, cyclic_recurrence m (by omega) u (pointTable r) x]
      change -(∑ j ∈ S, t j) ≡ -t h [ZMOD (2:ℤ)^(b+2)]
      rw [← hsum]
      simpa only [zero_add] using (hd.modEq_zero_int.add_right (t h)).neg
    apply hc.trans
    change -(↑(m.choose h) * cyclicInt m (u+h) _ x) ≡ _ [ZMOD _]
    rw [hprev]
    exact middle_product b _ _ (dyadic_choose_middle s) ih

#print axioms complete_period_indicator
#print axioms peak_indicator

end Paper7.FinitePrecision
