import Paper7.FinitePrecisionShiftMaximum

/-! Exact one-terminal price for every finite output width of the
right-shift function on a complete canonical box. -/

namespace Paper7.FinitePrecision

def shiftResidue (k : ℕ) (z : ℤ) := (z%(2:ℤ)^k).toNat
def shiftDefect (k s n : ℕ) := if shiftResidue k (shiftDiff s n)=0 then 0 else
  factOrder n-(shiftResidue k (shiftDiff s n)).factorization 2

private theorem shiftResidue_cast (k : ℕ) (z : ℤ) :
    (shiftResidue k z : ℤ)=z%(2:ℤ)^k := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem shiftResidue_lt (k : ℕ) (z : ℤ) : shiftResidue k z<2^k := by
  have h := Int.emod_lt_of_pos z (show (0:ℤ)<2^k by positivity)
  rw [←shiftResidue_cast] at h
  exact_mod_cast h

theorem shiftResidue_dvd {k b : ℕ} (hb:b≤k) (z : ℤ) :
    2^b∣shiftResidue k z ↔ (2:ℤ)^b∣z := by
  have h : (shiftResidue k z:ℤ)≡z [ZMOD (2:ℤ)^b] := by
    apply Int.ModEq.of_dvd (pow_dvd_pow (2:ℤ) hb)
    rw [shiftResidue_cast]
    exact Int.mod_modEq _ _
  have hcast : 2^b∣shiftResidue k z ↔ (2:ℤ)^b∣(shiftResidue k z:ℤ) := by
    exact_mod_cast (Iff.rfl : 2^b∣shiftResidue k z ↔ 2^b∣shiftResidue k z)
  rw [hcast,←Int.modEq_zero_iff_dvd,←Int.modEq_zero_iff_dvd]
  exact ⟨fun q=>h.symm.trans q,fun q=>h.trans q⟩

private theorem shiftCoefficient (N k s : ℕ) (i : UnaryBox N) :
    coefficientResidue k (shiftedTable N s) i=shiftResidue k (shiftDiff s (i ()).val) := by
  unfold coefficientResidue shiftedTable shiftResidue shiftDiff
  rw [unary_difference]

theorem price_shift_sup (N k s : ℕ) :
    terminalPrice k (shiftedTable N s)=Finset.univ.sup (fun i : UnaryBox N=>shiftDefect k s (i ()).val) := by
  unfold terminalPrice shiftDefect
  simp only [shiftCoefficient,factorialWeight,Fintype.prod_unique,factOrder]

private theorem shift_bound_active (t n k : ℕ)
    (hr:shiftResidue k (shiftDiff (t+1) (n+1))≠0) :
    cyclicLoss t n<k ∧ shiftDefect k (t+1) (n+1)≤endpointDefect t (cyclicLoss t n) := by
  let r := shiftResidue k (shiftDiff (t+1) (n+1))
  let b := cyclicLoss t n
  have hc : (2:ℤ)^b∣shiftDiff (t+1) (n+1) := shiftDiff_dvd t n
  have hb : b<k := by
    by_contra! h
    have hd : 2^k∣r := (shiftResidue_dvd (le_refl k) _).mpr ((pow_dvd_pow (2:ℤ) h).trans hc)
    exact (not_le_of_gt (shiftResidue_lt k _)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hd)
  have hd : 2^b∣r := (shiftResidue_dvd hb.le _).mpr hc
  have hv : b≤r.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hr).mp hd
  have hindex := factOrder_mono (shift_order_bound t n)
  refine ⟨hb,?_⟩
  rw [shiftDefect,if_neg hr]
  change factOrder (n+1)-r.factorization 2≤factOrder (shiftEndpoint t b)-b
  exact Nat.sub_le_sub_left hv _ |> (fun h=> (Nat.sub_le_sub_right hindex _).trans h)

theorem shiftDefect_endpoint (t b k : ℕ) (hb:b<k) :
    shiftDefect k (t+1) (shiftEndpoint t b)=endpointDefect t b := by
  let z := shiftDiff (t+1) (shiftEndpoint t b)
  let r := shiftResidue k z
  obtain ⟨hd,hnd⟩:=shiftEndpoint_content t b
  have hd' : 2^b∣r := (shiftResidue_dvd hb.le z).mpr hd
  have hn' : ¬2^(b+1)∣r := fun h=>hnd ((shiftResidue_dvd hb z).mp h)
  have hr : r≠0 := by rintro hz;apply hn';rw [hz];exact dvd_zero _
  have h₁ := (Nat.prime_two.pow_dvd_iff_le_factorization hr).mp hd'
  have h₂ : ¬b+1≤r.factorization 2 := fun q=>hn' ((Nat.prime_two.pow_dvd_iff_le_factorization hr).mpr q)
  have hv : r.factorization 2=b := by omega
  change (if r=0 then 0 else factOrder (shiftEndpoint t b)-r.factorization 2)=_
  rw [if_neg hr,hv];rfl

private theorem shiftDefect_zero (k s : ℕ) : shiftDefect k s 0=0 := by
  simp [shiftDefect,shiftResidue,shiftDiff,floorShift]

theorem shift_price_succ {k t w : ℕ} (hk:0<k) (hw:t+1+k≤w) :
    terminalPrice k (shiftedTable (2^w) (t+1))=
      if t=0 then 1 else endpointDefect t (k-1) := by
  rw [price_shift_sup]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    generalize (i ()).val=n
    cases n with
    | zero => simp [shiftDefect_zero]
    | succ n =>
      by_cases hr : shiftResidue k (shiftDiff (t+1) (n+1))=0
      · simp [shiftDefect,hr]
      · obtain ⟨hb,hd⟩ := shift_bound_active t n k hr
        by_cases ht : t=0
        · subst t;simpa only [if_true] using hd.trans (endpointDefect_one_bound _)
        · rw [if_neg ht]
          exact hd.trans (endpointDefect_mono t (Nat.pos_of_ne_zero ht) (by omega))
  · let b := if t=0 then 0 else k-1
    have hb : b<k := by dsimp [b];split_ifs <;> omega
    let i : UnaryBox (2^w) := fun _=>⟨shiftEndpoint t b,endpoint_fits hb hw⟩
    have h := Finset.le_sup (f:=fun j : UnaryBox (2^w)=>shiftDefect k (t+1) (j ()).val)
      (Finset.mem_univ i)
    change shiftDefect k (t+1) (shiftEndpoint t b)≤_ at h
    rw [shiftDefect_endpoint _ _ _ hb] at h
    by_cases ht : t=0
    · subst t;simpa only [b,if_true,endpointDefect_one_exact] using h
    · simpa only [b,if_neg ht] using h

theorem shift_price_zero (k N : ℕ) : terminalPrice k (shiftedTable N 0)=0 := by
  apply Nat.eq_zero_of_le_zero
  apply (least_word_terminal_exponent k (shiftedTable N 0)).2
  refine ⟨fun x=>((x ()).val : Word (0+k)),WordGate.input (0+k) (),fun x=>⟨by simp,?_⟩⟩
  simp [publicShift,shiftedTable,floorShift]

def shiftPrice : ℕ→ℕ→ℕ
  | 0,_=>0
  | 1,_=>1
  | t+2,k=>factOrder ((k+1)*2^(t+1))-(k-1)

theorem complete_shift_price {s k w : ℕ} (hk:0<k) (hw:s+k≤w) :
    terminalPrice k (shiftedTable (2^w) s)=shiftPrice s k := by
  cases s with
  | zero => exact shift_price_zero k (2^w)
  | succ t =>
    rw [shift_price_succ hk hw]
    cases t with
    | zero => simp [shiftPrice]
    | succ t => simp [shiftPrice,endpointDefect,shiftEndpoint,show k-1+2=k+1 by omega]

theorem least_shift_exponent {s k w : ℕ} (hk:0<k) (hw:s+k≤w) :
    IsLeast {a | WordTerminal k a (shiftedTable (2^w) s)} (shiftPrice s k) := by
  rw [←complete_shift_price hk hw];exact least_word_terminal_exponent _ _

theorem shiftPrice_popcount (t k : ℕ) (hk:0<k) :
    shiftPrice (t+2) k=(k+1)*(2^(t+1)-1)+2-(Nat.digits 2 (k+1)).sum := by
  simpa [shiftPrice,endpointDefect,shiftEndpoint,show k-1+2=k+1 by omega] using
    endpoint_popcount (t+1) k hk (by omega)

theorem three_bit_shift_cost : shiftPrice 3 3=13 := by
  rw [show 3=1+2 by decide,shiftPrice_popcount 1 3 (by decide)]
  decide

#print axioms shiftDefect_endpoint
#print axioms complete_shift_price
#print axioms least_shift_exponent
#print axioms shiftPrice_popcount
#print axioms three_bit_shift_cost

end Paper7.FinitePrecision
