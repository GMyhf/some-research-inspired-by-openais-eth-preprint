import Paper7.FinitePrecisionObservable

/-! An explicit sparse-sample circuit. Its only numerical inputs are the
values at retained Newton nodes. Coefficient multipliers are selected by
a finite search among residue digits and evaluated in genuine falling powers. -/

namespace Paper7.FinitePrecision

open scoped BigOperators

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] {last : ι → ℕ}

private def coefficientSolutions (p d : ℕ) (c : Word p) : Finset (Fin (2^p)) :=
  Finset.univ.filter (fun b => (d : Word p) * (b.val : Word p) = c)

def fallingMultiplier (p d : ℕ) (c : Word p) : ℤ :=
  let s := coefficientSolutions p d c
  if h : s.Nonempty then ((s.min' h).val : ℤ) else 0

theorem fallingMultiplier_spec (p d : ℕ) (c : Word p)
    (h : ∃ b : ℤ, (d : Word p) * (b : Word p) = c) :
    (d : Word p) * (fallingMultiplier p d c : Word p) = c := by
  obtain ⟨b,hb⟩ := h
  let t : Fin (2^p) := ⟨(b : Word p).val, ZMod.val_lt _⟩
  have ht : t ∈ coefficientSolutions p d c := by
    simp only [coefficientSolutions, Finset.mem_filter, Finset.mem_univ, true_and,
      t, ZMod.natCast_zmod_val]
    exact hb
  let s := coefficientSolutions p d c
  have hnon : s.Nonempty := ⟨t,ht⟩
  have hm := s.min'_mem hnon
  change s.min' hnon ∈ Finset.univ.filter _ at hm
  have hmult : fallingMultiplier p d c = ((s.min' hnon).val : ℤ) := by
    change (if h : s.Nonempty then ((s.min' h).val : ℤ) else 0) = _
    rw [dif_pos hnon]
  rw [hmult, Int.cast_natCast]
  exact (Finset.mem_filter.mp hm).2

noncomputable def maskedSamples (p : ℕ)
    (samples : {k : ClosedBox last // retained p k} → J → Word p) : ClosedBox last → J → Word p := by
  classical
  exact fun k => if h : retained p k then samples ⟨k,h⟩ else 0

/-- The compiler receives just the specified samples, never values outside
the retained lower set; every term is an integral falling polynomial. -/
noncomputable def sparsePolynomial (p : ℕ)
    (samples : {k : ClosedBox last // retained p k} → J → Word p) (j : J) : MvPolynomial ι ℤ := by
  classical
  exact ∑ k ∈ Finset.univ.filter (retained p), MvPolynomial.C
    (fallingMultiplier p (factorialWeight k) (column (maskedSamples p samples) k j)) *
      fallingPolynomial k

private theorem soluble_column {p : ℕ} {F : ClosedBox last → J → Word p}
    (hF : CoordinateGates p F) (k : ClosedBox last) (j : J) :
    ∃ b : ℤ, (factorialWeight k : Word p) * (b : Word p) = column F k j := by
  obtain ⟨P,hP⟩ := wordGate_representation (hF j)
  obtain ⟨b,hb⟩ := factorial_dvd_polynomial_difference P k
  refine ⟨b,?_⟩
  rw [column_of_polynomial F j P hP k, hb, Int.cast_mul, Int.cast_natCast]

theorem sparsePolynomial_correct {p : ℕ} {F : ClosedBox last → J → Word p}
    (hF : CoordinateGates p F) (j : J) (x : ClosedBox last) :
    evaluateWord p (sparsePolynomial p (fun k => F k.val) j) x = F x j := by
  classical
  have hs {k : ClosedBox last} (hk : retained p k) :
      column (maskedSamples p (fun q => F q.val)) k = column F k := by
    apply column_uses_lower_samples
    intro y hy
    simp only [maskedSamples, dif_pos (retained_lower hk hy)]
  have hr := congrFun (column_reconstruction F x) j
  rw [← hr]
  simp only [sparsePolynomial, evaluateWord, map_sum, Int.cast_sum, Finset.sum_filter, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, binomWeight]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : retained p k
  · simp only [if_pos hk, hs hk]
    have hm := fallingMultiplier_spec p (factorialWeight k) (column F k j) (soluble_column hF k j)
    simp only [map_mul, MvPolynomial.eval_C, eval_fallingPolynomial, Int.cast_mul, Int.cast_natCast]
    conv_rhs => rw [← hm]
    ring
  · simp only [if_neg hk, column_zero_unretained hF hk, Pi.zero_apply, mul_zero, map_zero, Int.cast_zero]

theorem sparsePolynomial_wordGate (p : ℕ)
    (samples : {k : ClosedBox last // retained p k} → J → Word p) (j : J) :
    WordGate (fun i => last i+1) p (evaluateWord p (sparsePolynomial p samples j)) :=
  polynomial_wordGate p _

#print axioms fallingMultiplier_spec
#print axioms sparsePolynomial_correct
#print axioms sparsePolynomial_wordGate

end Paper7.FinitePrecision
