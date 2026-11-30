import Paper7.FinitePrecisionCyclicDegree

/-! The tensor of the actual cyclic translation kernels acts on arbitrary
joint numerical inputs. Its exact content and worst surviving total degree
are attained by Boolean tables of independent point tests. -/

namespace Paper7.FinitePrecision

open scoped BigOperators

def translationKernel (s n : ℕ) (r : Word (s+1)) : ℤ :=
  cyclicInt (2^(s+1)) n (pointTable r) 0

/-- The coefficients are obtained by applying the actual cyclic-difference
operator to translated point indicators. They represent its action at any x. -/
theorem kernel_action (s n : ℕ) (f : Word (s+1) → ℤ) (x : Word (s+1)) :
    ∑ r : Word (s+1), translationKernel s n r * f (x+r) = cyclicInt (2^(s+1)) n f x := by
  simp only [translationKernel, cyclicInt, fwdDiff_iter_eq_sum_shift, nsmul_eq_mul, zsmul_eq_mul,
    zero_add, mul_one, Int.cast_id, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [pointTable, mul_ite, ite_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev CyclicInputs (s : ι → ℕ) := (i : ι) → Word (s i+1)

def jointCyclicOrder (s n : ι → ℕ) := ∑ i, cyclicLoss (s i) (n i)

/-- The tensor product of the coordinate difference operators in the standard
translation basis. Ordinary (unwrapped) binomial expansion is given below. -/
def cyclicMixed (s n : ι → ℕ) (F : CyclicInputs s → ℤ) (x : CyclicInputs s) : ℤ :=
  ∑ r : CyclicInputs s, (∏ i, translationKernel (s i) (n i) (r i)) * F (x+r)

theorem cyclicMixed_dvd (s n : ι → ℕ) (F : CyclicInputs s → ℤ) (x : CyclicInputs s) :
    (2:ℤ)^(jointCyclicOrder s n) ∣ cyclicMixed s n F x := by
  rw [cyclicMixed,jointCyclicOrder,← Finset.prod_pow_eq_pow_sum]
  apply Finset.dvd_sum
  intro r _
  apply dvd_mul_of_dvd_left
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact cyclic_dvd_at_order _ _ (pointTable (r i)) 0

theorem cyclicMixed_separable (s n : ι → ℕ) (f : (i : ι) → Word (s i+1) → ℤ) (x : CyclicInputs s) :
    cyclicMixed s n (fun y => ∏ i, f i (y i)) x =
      ∏ i, cyclicInt (2^(s i+1)) (n i) (f i) (x i) := by
  simp only [cyclicMixed, Pi.add_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : ι) (v : Word (s i+1)) =>
    translationKernel (s i) (n i) v * f i (x i+v))]
  exact Finset.prod_congr rfl fun i _ => kernel_action _ _ _ _

private theorem product_of_odd (z : ι → ℤ) (hz : ∀ i, ¬(2:ℤ) ∣ z i) : ¬(2:ℤ) ∣ ∏ i, z i := by
  intro hd
  have hi (i : ι) : z i ≡ 1 [ZMOD 2] := by
    have h := hz i
    change z i % 2 = 1 % 2
    omega
  have hh (S : Finset ι) : S.prod z ≡ 1 [ZMOD 2] := by
    induction S using Finset.induction_on with
    | empty => simp [Int.ModEq]
    | insert i S hn ih => simpa [hn] using (hi i).mul ih
  have hc := hd.modEq_zero_int.symm.trans (hh Finset.univ)
  norm_num [Int.ModEq] at hc

/-- An explicit Boolean table can be chosen to keep the first surviving bit
of each difference order, including zero order or an empty product of inputs. -/
theorem cyclicMixed_boolean_sharp (s n : ι → ℕ) :
    ∃ F : CyclicInputs s → ℤ, (∀ x, F x = 0 ∨ F x = 1) ∧
      ¬(2:ℤ)^(jointCyclicOrder s n+1) ∣ cyclicMixed s n F 0 := by
  classical
  choose f hfbit hsharp using fun i => boolean_order_witness (s i) (n i)
  let a (i : ι) := cyclicInt (2^(s i+1)) (n i) (f i) 0
  choose u hu using fun i => cyclic_dvd_at_order (s i) (n i) (f i) 0
  have huodd (i : ι) : ¬(2:ℤ) ∣ u i := by
    intro he
    apply hsharp i
    rw [hu i,pow_succ]
    exact mul_dvd_mul_left _ he
  let F (x : CyclicInputs s) := ∏ i, f i (x i)
  have hF (x : CyclicInputs s) : F x = 0 ∨ F x=1 := by
    by_cases hz : ∃ i, f i (x i)=0
    · obtain ⟨i,hi⟩ := hz
      exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact Or.inr (Finset.prod_eq_one (fun i _ => (hfbit i (x i)).resolve_left (fun h => hz ⟨i,h⟩)))
  refine ⟨F,hF,?_⟩
  rw [show cyclicMixed s n F 0 = ∏ i, a i from cyclicMixed_separable s n f 0]
  have ha : ∏ i, a i = (2:ℤ)^(jointCyclicOrder s n) * ∏ i, u i := by
    simp only [a,hu,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,jointCyclicOrder]
  rw [ha,pow_succ,mul_dvd_mul_iff_left (by positivity : (2:ℤ)^(jointCyclicOrder s n) ≠ 0)]
  exact product_of_odd u huodd

/-- The signed finite-box expression for the actual mixed cyclic derivative.
The sample F(x+j) uses arithmetic in the cyclic input words. -/
theorem cyclicMixed_binomial (s n : ι → ℕ) (F : CyclicInputs s → ℤ) (x : CyclicInputs s) :
    cyclicMixed s n F x = ∑ j : ClosedBox n, (∏ i, differenceWeight (n i) (j i)) *
      F (fun i => x i + ((j i).val : Word (s i+1))) := by
  classical
  have hk (i : ι) (r : Word (s i+1)) : translationKernel (s i) (n i) r =
      ∑ j : Fin (n i+1), differenceWeight (n i) j * pointTable r (j.val : Word (s i+1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => differenceWeight (n i) j * pointTable r (j : Word (s i+1)))]
    simp only [translationKernel,cyclicInt,fwdDiff_iter_eq_sum_shift,nsmul_eq_mul,zsmul_eq_mul,
      zero_add,mul_one,Int.cast_id,differenceWeight]
  simp only [cyclicMixed,hk,Fintype.prod_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let tag : CyclicInputs s := fun i => ((j i).val : Word (s i+1))
  have hf (r : CyclicInputs s) :
      (∏ i, pointTable (r i) (tag i)) = if tag=r then 1 else 0 := by
    by_cases he : tag=r
    · simp [he,pointTable]
    · have hn : ∃ i, tag i ≠ r i := by by_contra! hh; exact he (funext hh)
      obtain ⟨i,hi⟩ := hn
      rw [if_neg he]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp only [Finset.prod_mul_distrib]
  change ∑ r : CyclicInputs s,
    ((∏ i, differenceWeight (n i) (j i))*(∏ i, pointTable (r i) (tag i))) * F (x+r) = _
  simp only [hf,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

#print axioms kernel_action
#print axioms cyclicMixed_dvd
#print axioms cyclicMixed_boolean_sharp
#print axioms cyclicMixed_binomial

end Paper7.FinitePrecision
