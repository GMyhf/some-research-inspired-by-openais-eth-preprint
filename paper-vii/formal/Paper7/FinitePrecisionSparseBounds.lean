import Paper7.FinitePrecisionSparse
import Mathlib.Data.Sym.Card

/-! The source's exact universal factorial support count and total-degree
upper bound for the sparse Newton compiler, including arbitrary dimension. -/

namespace Paper7.FinitePrecision

open scoped BigOperators

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] {last : ι → ℕ}

instance decidableRetained (p : ℕ) (k : ClosedBox last) : Decidable (retained p k) :=
  inferInstanceAs (Decidable (¬ 2^p ∣ factorialWeight k))

private theorem factorial_half_le (n : ℕ) : n/2 ≤ n.factorial.factorization 2 := by
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp
  apply dvd_trans _ (Nat.factorial_dvd_factorial (Nat.mul_div_le n 2))
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mpr
  rw [Nat.factorization_factorial_mul Nat.prime_two]
  omega

omit [DecidableEq ι] in
theorem sum_halves_lt {p : ℕ} {k : ClosedBox last} (hk : retained p k) :
    (∑ i, (k i).val/2) < p := by
  have hf := (retained_iff p k).mp hk
  rw [factorialWeight, Nat.factorization_prod_apply (fun i _ => Nat.factorial_ne_zero (k i).val)] at hf
  exact (Finset.sum_le_sum (fun i _ => factorial_half_le (k i).val)).trans_lt hf

omit [DecidableEq ι] in
theorem retained_order_bound {p : ℕ} {k : ClosedBox last} (hk : retained p k) :
    (∑ i, (k i).val) ≤ Fintype.card ι+2*p-2 := by
  have hh := sum_halves_lt hk
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (f := fun i => (k i).val) (g := fun i => 1+2*((k i).val/2))
    (fun i _ => by dsimp only; omega)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    smul_eq_mul,mul_one] at h
  omega

private def halfBag (k : ClosedBox last) : Multiset (Option ι) :=
  ∑ i, Multiset.replicate ((k i).val/2) (some i)

private def bag (p : ℕ) (k : {k : ClosedBox last // retained p k}) : Sym (Option ι) (p-1) := by
  let h := halfBag k.val
  refine ⟨h + Multiset.replicate (p-1-h.card) none, ?_⟩
  have he : h.card = ∑ i, (k.val i).val/2 := by
    simp only [h,halfBag,Multiset.card_sum,Multiset.card_replicate]
  have hh := sum_halves_lt k.prop
  simp only [Multiset.card_add,Multiset.card_replicate]
  omega

private theorem bag_count (p : ℕ) (k : {k : ClosedBox last // retained p k}) (i : ι) :
    (bag p k).val.count (some i) = (k.val i).val/2 := by
  simp [bag,halfBag,Multiset.count_replicate,Multiset.count_sum']

private def parity (k : ClosedBox last) (i : ι) : Fin 2 :=
  ⟨(k i).val%2, Nat.mod_lt _ (by decide)⟩

/-- The number of retained sample nodes is bounded independently of input
side lengths, by parity vectors times a slack-padded stars-and-bars count. -/
theorem retained_count_bound (p : ℕ) (hp : 0 < p) (last : ι → ℕ) :
    Fintype.card {k : ClosedBox last // retained p k} ≤
      2^(Fintype.card ι) * (Fintype.card ι+p-1).choose (Fintype.card ι) := by
  classical
  let code (k : {k : ClosedBox last // retained p k}) : (ι → Fin 2) × Sym (Option ι) (p-1) :=
    (parity k.val,bag p k)
  have hinj : Function.Injective code := by
    intro k l he
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hbit := congrArg (fun t : (ι → Fin 2) × Sym (Option ι) (p-1) => (t.1 i).val) he
    have hhigh := congrArg (fun t : (ι → Fin 2) × Sym (Option ι) (p-1) => t.2.val.count (some i)) he
    simp only [code,bag_count] at hhigh
    change (k.val i).val%2=(l.val i).val%2 at hbit
    omega
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Sym.card_sym_eq_choose,
    Fintype.card_option] at hcard
  have htop : Fintype.card ι+1+(p-1)-1 = Fintype.card ι+p-1 := by omega
  rw [htop, Nat.choose_symm_of_eq_add (show Fintype.card ι+p-1 = (p-1)+Fintype.card ι by omega)] at hcard
  exact hcard

omit [DecidableEq ι] in
private theorem fallingDegree (k : ClosedBox last) :
    (fallingPolynomial k).totalDegree ≤ ∑ i, (k i).val := by
  apply (MvPolynomial.totalDegree_finset_prod _ _).trans
  apply Finset.sum_le_sum
  intro i _
  induction (k i).val with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right,Polynomial.eval₂_mul,Polynomial.eval₂_sub,Polynomial.eval₂_X,
      Polynomial.eval₂_natCast]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    have hx := MvPolynomial.totalDegree_sub_C_le (MvPolynomial.X (R:=ℤ) i) (n:ℤ)
    simp only [map_natCast] at hx
    rw [MvPolynomial.totalDegree_X] at hx
    omega

attribute [-instance] decidableRetained in
/-- This bounds the total degree of the actual polynomial constructed
solely from retained samples, even for data not consistent with a program. -/
theorem sparsePolynomial_degree (p : ℕ)
    (samples : {k : ClosedBox last // retained p k} → J → Word p) (j : J) :
    (sparsePolynomial p samples j).totalDegree ≤ Fintype.card ι+2*p-2 := by
  classical
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C,zero_add]
  exact (fallingDegree k).trans (retained_order_bound (Finset.mem_filter.mp hk).2)

#print axioms retained_order_bound
#print axioms retained_count_bound
#print axioms sparsePolynomial_degree

end Paper7.FinitePrecision
