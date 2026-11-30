import Paper7.FinitePrecisionShiftPrice

/-! The first binomial index attaining the full defect for an s≥2 bit shift.
At s=2 the last odd factorial index has the same valuation as its predecessor. -/

namespace Paper7.SampleCurve

open FinitePrecision

def blockCount (u k : ℕ) := if u=0 then 2*((k+1)/2) else k+1
def firstOrder (u k : ℕ) := blockCount u k * 2^(u+1)

theorem count_bounds (u k : ℕ) (hk:0<k) : 2≤blockCount u k ∧ blockCount u k≤k+1 := by
  unfold blockCount
  split_ifs <;> omega

private theorem fact_succ (n : ℕ) : factOrder (n+1) = (n+1).factorization 2 + factOrder n := by
  simp [factOrder,Nat.factorial_succ,Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]

private theorem fact_even {n E : ℕ} (hn:n<E) (even:2∣E) : factOrder n<factOrder E := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show E≠0 by omega)
  have v : 1≤(c+1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp (by simpa using even)
  have h := factOrder_mono (show n≤c by omega)
  rw [fact_succ]
  omega

private theorem fact_last (k:ℕ) : factOrder (2*((k+1)/2))=factOrder (k+1) := by
  let C := 2*((k+1)/2)
  by_cases h : C=k+1
  · change factOrder C=_
    rw [h]
  · have e : k+1=C+1 := by dsimp only [C] at *;omega
    change factOrder C=_
    rw [e,fact_succ]
    have odd : ¬2∣C+1 := by dsimp only [C];omega
    simp [Nat.factorization_eq_zero_of_not_dvd odd]

private theorem endpoint_formula (u b : ℕ) :
    endpointDefect (u+1) b=(2^(u+1)-2)*(b+2)+2+factOrder (b+2) := by
  have h := factOrder_scale (b+2) (u+1)
  have p : 2≤2^(u+1) := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_left 1 u)
  have s := Nat.sub_mul (2^(u+1)) 2 (b+2)
  have le := Nat.mul_le_mul_right (b+2) p
  unfold endpointDefect shiftEndpoint
  omega

theorem full_endpoint (u k : ℕ) (hk : 0<k) :
    shiftPrice (u+2) k=endpointDefect (u+1) (k-1) := by
  simp only [shiftPrice,endpointDefect,shiftEndpoint,show k-1+2=k+1 by omega]

theorem full_positive (u k : ℕ) (hk : 0<k) : 2≤shiftPrice (u+2) k := by
  rw [full_endpoint u k hk,endpoint_formula]
  omega

theorem first_endpoint (u k : ℕ) (hk:0<k) :
    endpointDefect (u+1) (blockCount u k-2)=shiftPrice (u+2) k := by
  have hb := (count_bounds u k hk).1
  rw [full_endpoint u k hk,endpoint_formula,endpoint_formula,Nat.sub_add_cancel hb,show k-1+2=k+1 by omega]
  by_cases hu : u=0
  · subst u
    simp [blockCount,fact_last]
  · simp [blockCount,hu]

private theorem prior_endpoint {u k b:ℕ} (hk:0<k) (hb:b+2<blockCount u k) :
    endpointDefect (u+1) b < shiftPrice (u+2) k := by
  rw [full_endpoint u k hk,endpoint_formula,endpoint_formula,show k-1+2=k+1 by omega]
  by_cases hu : u=0
  · subst u
    simp [blockCount] at hb
    have h := fact_even hb (dvd_mul_right 2 _)
    rw [fact_last] at h
    simpa using h
  · simp only [blockCount,if_neg hu] at hb
    have pw : 2<2^(u+1) := by
      simpa only [pow_one] using Nat.pow_lt_pow_right (by decide : 1<2) (show 1<u+1 by omega)
    exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hb (by omega : 0<2^(u+1)-2)) _)
      (factOrder_mono hb.le)

private theorem endpoint_even (u b : ℕ) : 2 ∣ shiftEndpoint (u+1) b := by
  exact ⟨(b+2)*2^u,by simp only [shiftEndpoint,pow_succ];ring⟩

/-- The finite-word coefficient is read modulo 2^k. Before the first attaining
order it has a strict surplus dyadic factor at the optimal terminal exponent. -/
theorem first_coefficient {u k n : ℕ} (hk:0<k)
    (active:shiftResidue k (shiftDiff (u+2) n)≠0) :
    factOrder n ≤ shiftPrice (u+2) k + (shiftResidue k (shiftDiff (u+2) n)).factorization 2 ∧
    (n < firstOrder u k → factOrder n < shiftPrice (u+2) k + (shiftResidue k (shiftDiff (u+2) n)).factorization 2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by
    rintro rfl
    exact active (by simp [shiftResidue,shiftDiff,floorShift]))
  let r := shiftResidue k (shiftDiff (u+2) (n+1))
  let b := cyclicLoss (u+1) n
  let E := shiftEndpoint (u+1) b
  have dv : (2:ℤ)^b ∣ shiftDiff (u+2) (n+1) := shiftDiff_dvd (u+1) n
  have bk : b<k := by
    by_contra! h
    have e : 2^k ∣ r := (shiftResidue_dvd (le_refl k) _).mpr ((pow_dvd_pow (2:ℤ) h).trans dv)
    exact (not_le.mpr (shiftResidue_lt k _)) (Nat.le_of_dvd (Nat.pos_of_ne_zero active) e)
  have vb : b≤r.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization active).mp ((shiftResidue_dvd bk.le _).mpr dv)
  have le : n+1≤E := shift_order_bound (u+1) n
  have bound := endpointDefect_mono (u+1) (Nat.succ_pos _) (show b≤k-1 by omega)
  rw [←full_endpoint u k hk] at bound
  change factOrder E-b≤_ at bound
  have mono := factOrder_mono le
  change factOrder (n+1) ≤ _+r.factorization 2 ∧ _
  refine ⟨by omega,fun small => ?_⟩
  change factOrder (n+1)<_+r.factorization 2
  rcases lt_or_eq_of_le le with lt|eqn
  · have strict := fact_even lt (endpoint_even u b)
    omega
  · change n+1<firstOrder u k at small
    rw [eqn] at small ⊢
    have before : b+2<blockCount u k := by
      exact Nat.lt_of_mul_lt_mul_right (show (b+2)*2^(u+1)<blockCount u k*2^(u+1) from small)
    have strict := prior_endpoint hk before
    change factOrder E-b < _ at strict
    omega

#print axioms first_endpoint
#print axioms first_coefficient

end Paper7.SampleCurve
