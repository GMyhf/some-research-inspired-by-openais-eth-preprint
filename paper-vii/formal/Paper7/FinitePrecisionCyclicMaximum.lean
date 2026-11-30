import Paper7.FinitePrecisionCyclicProduct

/-! The largest surviving total degree is attained by an explicit order
and a Boolean table. Every finite cyclic table admits a global Newton
expansion using only the exact, finite precision-dependent support. -/

namespace Paper7.FinitePrecision

open scoped BigOperators

theorem loss_peak (s b : ℕ) : cyclicLoss s (peak s b) = b := by
  let h := 2^s
  have hp : 0 < h := by dsimp [h]; positivity
  have h1 : (b+1)*h ≤ peak s b := by
    change (b+1)*h ≤ (b+2)*h-1
    rw [show b+2=b+1+1 by omega,Nat.add_mul (b+1) 1 h,one_mul]
    omega
  have h2 : peak s b < (b+2)*h := by
    change (b+2)*h-1 < (b+2)*h
    have hhd : 0 < (b+2)*h := by positivity
    omega
  have hl := (Nat.le_div_iff_mul_le hp).mpr h1
  have hu := (Nat.div_lt_iff_lt_mul hp).mpr h2
  change peak s b / h -1 = b
  omega

theorem peak_decompose (s b : ℕ) : peak s b = 2^(s+1)-1 + b*2^s := by
  have hp : 0 < 2^s := by positivity
  simp only [peak, Nat.add_mul,pow_succ]
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def maxCyclicDegree (s : ι → ℕ) (p : ℕ) : ℕ :=
  (∑ i, (2^(s i+1)-1)) + (p-1)*Finset.univ.sup (fun i => 2^(s i))

omit [DecidableEq ι] in
theorem joint_degree_bound (s n : ι → ℕ) (p : ℕ) (hμ : jointCyclicOrder s n < p) :
    (∑ i, n i) ≤ maxCyclicDegree s p := by
  let H := Finset.univ.sup (fun i => 2^(s i))
  have hrow (i : ι) : n i ≤ (2^(s i+1)-1) + cyclicLoss (s i) (n i)*H := by
    have hi := order_le_peak (s i) (n i)
    rw [peak_decompose] at hi
    have hH : 2^(s i) ≤ H := Finset.le_sup (f := fun j => 2^(s j)) (Finset.mem_univ i)
    exact hi.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hH) _)
  have htot := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hrow i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at htot
  exact htot.trans (Nat.add_le_add_left (Nat.mul_le_mul_right H
    (show jointCyclicOrder s n ≤ p-1 by omega)) _)

/-- The maximum total order of a nonzero word difference, never assuming
attainability or functional degree as an input. -/
theorem largest_nonzero_cyclic_degree [Nonempty ι] (s : ι → ℕ) (p : ℕ) (hp : 0 < p) :
    (∀ (n : ι → ℕ) (f : CyclicInputs s → ℤ) x,
       (cyclicMixed s n f x : Word p) ≠ 0 → (∑ i, n i) ≤ maxCyclicDegree s p) ∧
    ∃ (n : ι → ℕ) (F : CyclicInputs s → ℤ), (∀ x, F x = 0 ∨ F x=1) ∧
      (∑ i, n i)=maxCyclicDegree s p ∧ (cyclicMixed s n F 0 : Word p) ≠ 0 := by
  classical
  constructor
  · intro n f x h
    apply joint_degree_bound
    by_contra! hh
    apply h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    have hd := (pow_dvd_pow (2:ℤ) hh).trans (cyclicMixed_dvd s n f x)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hd
  · obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty (α := ι))
      (fun i => 2^(s i))
    let b (i : ι) := if i=j then p-1 else 0
    let n (i : ι) := peak (s i) (b i)
    have horders : jointCyclicOrder s n = p-1 := by simp [jointCyclicOrder,n,loss_peak,b]
    obtain ⟨F,hbool,hF⟩ := cyclicMixed_boolean_sharp s n
    refine ⟨n,F,hbool,?_,?_⟩
    · simp only [n,peak_decompose,Finset.sum_add_distrib,maxCyclicDegree,hj,b,ite_mul,zero_mul,
        Finset.sum_ite_eq',Finset.mem_univ,if_true]
    · intro hz
      apply hF
      rw [horders,Nat.sub_one_add_one_eq_of_pos hp]
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using hd

private theorem truncated_kernel (s p : ℕ) (hp : 0 < p) (x : ℕ) (r : Word (s+1)) :
    ∑ k : Fin (peak s (p-1)+1), (binomial x k : Word p) * (translationKernel s k r : Word p) =
      (pointTable r (x : Word (s+1)) : Word p) := by
  let d := peak s (p-1)
  let a (j : ℕ) : Word p := (binomial x j : Word p)*(translationKernel s j r : Word p)
  have he := shift_eq_sum_fwdDiff_iter (1 : Word (s+1)) (pointTable r) x 0
  have he' := congrArg (fun z : ℤ => (z : Word p)) he.symm
  have hsum : (∑ j ∈ Finset.range (x+1), a j) = (pointTable r (x : Word (s+1)) : Word p) := by
    simpa only [a,binomial,translationKernel,cyclicInt,nsmul_eq_mul,mul_one,zero_add,
      Int.cast_sum,Int.cast_mul,Int.cast_natCast] using he'
  have ahigh (j : ℕ) (hj : d < j) : a j=0 := by
    have hstep : (p+1)*2^s ≤ j := by
      have hh : (p-1+2)*2^s ≤ j := by rw [← show peak s (p-1)+1=(p-1+2)*2^s from
        Nat.sub_one_add_one_eq_of_pos (by positivity)]; exact Nat.succ_le_of_lt hj
      simpa only [show p-1+2=p+1 by omega] using hh
    have hd := cyclic_block_dvd s j (pointTable r) 0 p hstep
    have hz : (translationKernel s j r : Word p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hd)
    simp only [a,hz,mul_zero]
  rw [Fin.sum_univ_eq_sum_range a, ← hsum]
  by_cases h : d ≤ x
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    exact fun i _ hi => ahigh i (by simpa only [Finset.mem_range,Nat.lt_succ_iff,not_le] using hi)
  · symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_of_not_ge h)))
    intro i _ hi
    have hix : x < i := by simpa only [Finset.mem_range,Nat.lt_succ_iff,not_le] using hi
    simp only [a,binomial,Nat.choose_eq_zero_of_lt hix,Nat.cast_zero,Int.cast_zero,zero_mul]

/-- A single finite Newton formula works for every nonnegative input tuple.
The only admitted coefficients have joint loss below p and hence total order
bounded by maxCyclicDegree. The formula samples the periodic extension. -/
theorem global_cyclic_newton (s : ι → ℕ) (p : ℕ) (hp : 0 < p)
    (F : CyclicInputs s → ℤ) (x : ι → ℕ) :
    ∑ k : ClosedBox (fun i => peak (s i) (p-1)),
      (if jointCyclicOrder s (fun i => (k i).val) < p then
        ((∏ i, binomial (x i) (k i) : ℤ) : Word p) *
          (cyclicMixed s (fun i => (k i).val) F 0 : Word p) else 0) =
        (F (fun i => (x i : Word (s i+1))) : Word p) := by
  classical
  have he (k : ClosedBox (fun i => peak (s i) (p-1))) : (if jointCyclicOrder s (fun i => (k i).val)<p then
      ((∏ i, binomial (x i) (k i) : ℤ) : Word p) *
      (cyclicMixed s (fun i => (k i).val) F 0 : Word p) else 0) =
      ((∏ i, binomial (x i) (k i) : ℤ) : Word p) *
      (cyclicMixed s (fun i => (k i).val) F 0 : Word p) := by
    split_ifs with h
    · rfl
    · have hh := (pow_dvd_pow (2:ℤ) (le_of_not_gt h)).trans (cyclicMixed_dvd s _ F 0)
      have hz : (cyclicMixed s (fun i => (k i).val) F 0 : Word p)=0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh)
      rw [hz,mul_zero]
  rw [Finset.sum_congr rfl (fun k _ => he k)]
  simp only [cyclicMixed,zero_add,Int.cast_sum,Int.cast_mul,Int.cast_prod,Finset.mul_sum,← mul_assoc,
    ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have hk (r : CyclicInputs s) :
      (∑ k : ClosedBox (fun i => peak (s i) (p-1)), ∏ i,
        (binomial (x i) (k i) : Word p) * (translationKernel (s i) (k i) (r i) : Word p)) =
      ∏ i, (pointTable (r i) (x i : Word (s i+1)) : Word p) := by
    rw [← Fintype.prod_sum (fun (i : ι) (j : Fin (peak (s i) (p-1)+1)) =>
      (binomial (x i) j : Word p) * (translationKernel (s i) j (r i) : Word p))]
    exact Finset.prod_congr rfl (fun i _ => truncated_kernel _ _ hp _ _)
  simp only [hk]
  let y : CyclicInputs s := fun i => (x i : Word (s i+1))
  have hflag (r : CyclicInputs s) :
      (∏ i, (pointTable (r i) (y i) : Word p)) = if y=r then 1 else 0 := by
    by_cases h : y=r
    · simp [h,pointTable]
    · have hn : ∃ i, y i ≠ r i := by by_contra! hh; exact h (funext hh)
      obtain ⟨i,hi⟩ := hn
      rw [if_neg h]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [pointTable,hi]
  change (∑ r : CyclicInputs s, (∏ i, (pointTable (r i) (y i) : Word p)) * (F r : Word p)) = _
  simp only [hflag,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

#print axioms joint_degree_bound
#print axioms largest_nonzero_cyclic_degree
#print axioms global_cyclic_newton

end Paper7.FinitePrecision
