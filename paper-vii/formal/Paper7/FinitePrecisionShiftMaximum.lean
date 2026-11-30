import Paper7.FinitePrecisionShiftDifference

/-! The actual extrema of the dyadic factorial defects at the orders
where the integer shift has minimum possible coefficient valuation. -/

namespace Paper7.FinitePrecision

def factOrder (n : ℕ) := n.factorial.factorization 2
def endpointDefect (t b : ℕ) := factOrder (shiftEndpoint t b)-b

theorem factOrder_mono : Monotone factOrder := by
  intro j k h
  exact ((Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero k)).mpr
    (Nat.factorial_dvd_factorial h)) 2

theorem factOrder_scale (n t : ℕ) :
    factOrder (n*2^t)+n=2^t*n+factOrder n := by
  induction t with
  | zero => simp [Nat.add_comm]
  | succ t ih =>
    rw [show n*2^(t+1)=2*(n*2^t) by ring]
    have h : factOrder (2*(n*2^t))=factOrder (n*2^t)+n*2^t :=
      Nat.factorization_factorial_mul Nat.prime_two
    rw [h,pow_succ]
    nlinarith

theorem factOrder_digit_sum (n : ℕ) : factOrder n=n-(Nat.digits 2 n).sum := by
  simpa only [Nat.reduceSubDiff,one_mul,factOrder] using Nat.sub_one_mul_factorization_factorial (n:=n) Nat.prime_two

private theorem member_le_sum {n : ℕ} {xs : List ℕ} (h : n∈xs) : n≤xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · exact (ih h).trans (by simp)

theorem factOrder_lt (n : ℕ) (hn:0<n) : factOrder n<n := by
  let d := Nat.digits 2 n
  have hd : d≠[] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  have hlast : d.getLast hd≠0 := Nat.getLast_digit_ne_zero 2 hn.ne'
  have hle : d.getLast hd≤d.sum := member_le_sum (List.getLast_mem hd)
  rw [factOrder_digit_sum]
  change n-d.sum<n
  omega

theorem endpointDefect_one_bound (b : ℕ) : endpointDefect 0 b≤1 := by
  have h := factOrder_lt (b+2) (by omega)
  simp only [endpointDefect,shiftEndpoint,pow_zero,mul_one]
  omega

theorem endpointDefect_one_exact : endpointDefect 0 0=1 := by
  change (2:ℕ).factorial.factorization 2 - 0 = 1
  norm_num [Nat.factorial,Nat.prime_two.factorization_self]

theorem endpointDefect_mono (t : ℕ) (ht:0<t) : Monotone (endpointDefect t) := by
  apply monotone_nat_of_le_succ
  intro b
  have h1 := factOrder_scale (b+2) t
  have h2 := factOrder_scale (b+1+2) t
  have h3 : factOrder (b+2)≤factOrder (b+1+2) := factOrder_mono (by omega)
  have h4 : 2≤2^t := by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) ht
  unfold endpointDefect shiftEndpoint
  have h5 : 2^t*(b+1+2)=2^t*(b+2)+2^t := by ring
  rw [h5] at h2
  omega

theorem endpoint_fits {t b k w : ℕ} (hb:b<k) (hw:t+1+k≤w) : shiftEndpoint t b<2^w := by
  have hb' : b+2≤k+1 := by omega
  have hk : k+1<2^(k+1) := Nat.lt_two_pow_self
  calc
    shiftEndpoint t b ≤ (k+1)*2^t := Nat.mul_le_mul_right _ hb'
    _ < 2^(k+1)*2^t := Nat.mul_lt_mul_of_pos_right hk (by positivity)
    _ = 2^(t+1+k) := by rw [←pow_add];congr 1;omega
    _ ≤ 2^w := Nat.pow_le_pow_right (by decide) hw

theorem endpoint_popcount (t k : ℕ) (hk : 0<k) (ht : 0<t) :
    endpointDefect t (k-1)=(k+1)*(2^t-1)+2-(Nat.digits 2 (k+1)).sum := by
  have h := factOrder_scale (k+1) t
  have hd := Nat.digit_sum_le 2 (k+1)
  have hp : 1≤2^t := Nat.two_pow_pos t
  have htwo : 2≤2^t := by simpa using Nat.pow_le_pow_right (by decide : 0<2) ht
  rw [factOrder_digit_sum (k+1)] at h
  have he : (k+1)*(2^t-1)+(k+1)=2^t*(k+1) := by
    calc
      (k+1)*(2^t-1)+(k+1)=(k+1)*((2^t-1)+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hp,mul_comm]
  have hh : k+1≤(k+1)*(2^t-1) := by
    simpa using Nat.mul_le_mul_left (k+1) (by omega : 1≤2^t-1)
  unfold endpointDefect shiftEndpoint
  rw [show k-1+2=k+1 by omega]
  omega

#print axioms endpointDefect_mono
#print axioms endpoint_popcount

end Paper7.FinitePrecision
