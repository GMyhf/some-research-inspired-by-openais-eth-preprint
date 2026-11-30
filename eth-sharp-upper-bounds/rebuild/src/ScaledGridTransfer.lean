import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Coefficients from a scaled grid

Clearing the actual node denominators gives an integral divided difference.
A monic remainder controls its action on all powers, even above the order
of the divided difference.
-/

namespace ScaledGridTransfer

open Polynomial
open scoped BigOperators

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The product of the monic linear factors for a set of node indices. -/
noncomputable def nodePolynomial {I : Type*} (x : I → R) (s : Finset I) : R[X] :=
  ∏ i ∈ s, (X - C (x i))

/-- Denominator of the Lagrange weight at node i. -/
def denominator {k : ℕ} (x : Fin (k + 1) → R) (i : Fin (k + 1)) : R :=
  ∏ j ∈ Finset.univ.erase i, (x i - x j)

omit [IsDomain R] in
theorem node_monic {I : Type*} (x : I → R) (s : Finset I) :
    (nodePolynomial x s).Monic := monic_prod_X_sub_C x s

theorem node_degree {I : Type*} (x : I → R) (s : Finset I) :
    (nodePolynomial x s).natDegree = s.card := by
  unfold nodePolynomial
  rw [natDegree_prod_of_monic s (fun i => X - C (x i)) (fun i _ => monic_X_sub_C (x i))]
  simp

omit [IsDomain R] in
theorem node_eval {I : Type*} (x : I → R) (s : Finset I) (z : R) :
    (nodePolynomial x s).eval z = ∏ i ∈ s, (z - x i) := by
  simp [nodePolynomial, eval_prod]

omit [IsDomain R] in
theorem node_eval_zero {I : Type*} (x : I → R) (s : Finset I) {i : I} (hi : i ∈ s) :
    (nodePolynomial x s).eval (x i) = 0 := by
  rw [node_eval]
  exact Finset.prod_eq_zero hi (sub_self _)

theorem erased_top {k : ℕ} (x : Fin (k + 1) → R) (i : Fin (k + 1)) :
    (nodePolynomial x (Finset.univ.erase i)).coeff k = 1 := by
  have hd : (nodePolynomial x (Finset.univ.erase i)).natDegree = k := by
    rw [node_degree, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have h := (node_monic x (Finset.univ.erase i)).coeff_natDegree
  simpa only [hd] using h

/-- Interpolation after clearing the node denominators.  The coefficient
on the right belongs to the original integral domain, for every polynomial. -/
theorem cleared_divided_difference {k : ℕ} (x : Fin (k + 1) → R)
    (hx : Function.Injective x) (c : R) (weight : Fin (k + 1) → R)
    (hw : ∀ i, weight i * denominator x i = c) (f : R[X]) :
    (∑ i, weight i * f.eval (x i)) =
        c * (f %ₘ nodePolynomial x Finset.univ).coeff k := by
  classical
  let g := nodePolynomial x Finset.univ
  let rem := f %ₘ g
  let interp := ∑ i, C (weight i * f.eval (x i)) *
    nodePolynomial x (Finset.univ.erase i)
  have gd : g.natDegree = k + 1 := by simp [g, node_degree]
  have gone : g ≠ 1 := by
    intro h
    simp [h] at gd
  have rd : rem.natDegree ≤ k := by
    have h := natDegree_modByMonic_lt f (node_monic x Finset.univ) gone
    change rem.natDegree < g.natDegree at h
    omega
  have reval (j : Fin (k + 1)) : rem.eval (x j) = f.eval (x j) := by
    have h := congrArg (eval (x j)) (modByMonic_add_div f (node_monic x Finset.univ))
    simpa [rem, g, eval_add, eval_mul, node_eval_zero x _ (Finset.mem_univ j)] using h
  have idg : interp.natDegree ≤ k := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    rw [node_degree, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have ieval (j : Fin (k + 1)) : interp.eval (x j) = c * f.eval (x j) := by
    dsimp [interp]
    rw [eval_finset_sum, Finset.sum_eq_single j]
    · rw [eval_mul, eval_C, node_eval]
      change weight j * f.eval (x j) * denominator x j = _
      rw [mul_right_comm, hw]
    · intro i _ hij
      rw [eval_mul, node_eval_zero x _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        mul_zero]
    · simp
  have hpoly : interp = C c * rem := by
    apply sub_eq_zero.mp
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
    · intro j
      simp [eval_sub, eval_mul, ieval, reval]
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans
        (max_le idg ((natDegree_C_mul_le _ _).trans rd)))
  have hcoef := congrArg (fun p : R[X] => p.coeff k) hpoly
  simpa only [interp, rem, g, finset_sum_coeff, coeff_C_mul, erased_top, mul_one] using hcoef

/-- Integral monomial response of the divided difference. -/
noncomputable def moment {k : ℕ} (x : Fin (k + 1) → R) (n : ℕ) : R :=
  (((X : R[X]) ^ n) %ₘ nodePolynomial x Finset.univ).coeff k

theorem cleared_moment {k : ℕ} (x : Fin (k + 1) → R) (hx : Function.Injective x)
    (c : R) (weight : Fin (k + 1) → R) (hw : ∀ i, weight i * denominator x i = c) (n : ℕ) :
    (∑ i, weight i * (x i) ^ n) = c * moment x n := by
  simpa [moment] using cleared_divided_difference x hx c weight hw (X ^ n)

theorem moment_small {k n : ℕ} (x : Fin (k + 1) → R) (hn : n ≤ k) :
    moment x n = if k = n then 1 else 0 := by
  have hd : (nodePolynomial x Finset.univ).degree = ↑(k + 1) := by
    rw [degree_eq_natDegree (node_monic x Finset.univ).ne_zero, node_degree]
    simp
  unfold moment
  rw [(modByMonic_eq_self_iff (node_monic x Finset.univ)).mpr ?_, coeff_X_pow]
  rw [degree_X_pow, hd]
  exact_mod_cast Nat.lt_succ_of_le hn

section Box

variable {I : Type*} [Fintype I]

/-- All arithmetic in this divided difference is in the original ring. -/
noncomputable def boxSum (α : I →₀ ℕ) (x weight : (i : I) → Fin (α i + 1) → R)
    (scale : R) (f : MvPolynomial I R) : R := by
  classical
  exact ∑ t : (i : I) → Fin (α i + 1), (∏ i, weight i (t i)) *
    MvPolynomial.eval (fun i => scale * x i (t i)) f

theorem box_monomial (α β : I →₀ ℕ) (x weight : (i : I) → Fin (α i + 1) → R)
    (hx : ∀ i, Function.Injective (x i)) (π : R) (b : ℕ) (loss : I → ℕ)
    (hw : ∀ i j, weight i j * denominator (x i) j = π ^ loss i) (a : R) :
    boxSum α x weight (π ^ b) (MvPolynomial.monomial β a) =
      a * (π ^ ((∑ i, loss i) + b * ∑ i, β i) * ∏ i, moment (x i) (β i)) := by
  classical
  have per (i : I) :
      (∑ j, weight i j * (π ^ b * x i j) ^ β i) =
        π ^ (loss i + b * β i) * moment (x i) (β i) := by
    calc
      _ = (π ^ b) ^ β i * ∑ j, weight i j * x i j ^ β i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_pow]
        ac_rfl
      _ = _ := by
        rw [cleared_moment _ (hx i) _ _ (hw i), pow_add, pow_mul]
        ac_rfl
  calc
    _ = a * ∑ t : (i : I) → Fin (α i + 1),
        ∏ i, (weight i (t i) * (π ^ b * x i (t i)) ^ β i) := by
      unfold boxSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Finset.prod_mul_distrib]
      ac_rfl
    _ = a * ∏ i, ∑ j, weight i j * (π ^ b * x i j) ^ β i := by rw [Fintype.prod_sum]
    _ = _ := by
      simp_rw [per]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum]

/-- Clearing and scaling isolate the chosen formal coefficient modulo one
additional power of π. There is no degree hypothesis on the polynomial. -/
theorem box_congruence (α : I →₀ ℕ) (x weight : (i : I) → Fin (α i + 1) → R)
    (hx : ∀ i, Function.Injective (x i)) (π : R) (b : ℕ) (hb : 0 < b) (loss : I → ℕ)
    (hw : ∀ i j, weight i j * denominator (x i) j = π ^ loss i) (f : MvPolynomial I R) :
    π ^ (((∑ i, loss i) + b * ∑ i, α i) + 1) ∣
      boxSum α x weight (π ^ b) f -
        π ^ ((∑ i, loss i) + b * ∑ i, α i) * f.coeff α := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    have hadd : boxSum α x weight (π ^ b) (f + g) =
        boxSum α x weight (π ^ b) f + boxSum α x weight (π ^ b) g := by
      simp only [boxSum, map_add, mul_add, Finset.sum_add_distrib]
    rw [hadd, MvPolynomial.coeff_add, mul_add, add_sub_add_comm]
    exact dvd_add hf hg
  | monomial β a =>
    rw [box_monomial α β x weight hx π b loss hw, MvPolynomial.coeff_monomial]
    by_cases h : β = α
    · subst β
      simp [moment_small, mul_comm]
    · simp only [h, if_false, mul_zero, sub_zero]
      by_cases hle : ∀ i, α i ≤ β i
      · have hex : ∃ i, α i < β i := by
          by_contra! hn
          exact h (Finsupp.ext fun i => le_antisymm (hn i) (hle i))
        obtain ⟨i, hi⟩ := hex
        have htot : (∑ i, α i) < ∑ i, β i :=
          Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hi⟩
        have hbig := Nat.mul_lt_mul_of_pos_left htot hb
        apply dvd_mul_of_dvd_right
        apply dvd_mul_of_dvd_left
        apply pow_dvd_pow
        omega
      · push_neg at hle
        obtain ⟨i, hi⟩ := hle
        have hz : (∏ i, moment (x i) (β i)) = 0 := by
          exact Finset.prod_eq_zero (Finset.mem_univ i)
            (by simp [moment_small _ hi.le, Nat.ne_of_gt hi])
        simp [hz]

/-- Finite-precision transfer for unrestricted multivariate polynomials.
At each coordinate the actual Lagrange denominators divide the supplied
common power of π. -/
theorem coefficient_from_box (α : I →₀ ℕ) (x : (i : I) → Fin (α i + 1) → R)
    (hx : ∀ i, Function.Injective (x i)) (π : R) (hπ : π ≠ 0) (b : ℕ) (hb : 0 < b)
    (loss : I → ℕ) (hden : ∀ i j, denominator (x i) j ∣ π ^ loss i)
    (p : ℕ) (hp : (∑ i, loss i) + b * (∑ i, α i) + 1 ≤ p)
    (f g : MvPolynomial I R)
    (hval : ∀ t : (i : I) → Fin (α i + 1), π ^ p ∣
      MvPolynomial.eval (fun i => π ^ b * x i (t i)) f -
      MvPolynomial.eval (fun i => π ^ b * x i (t i)) g) :
    π ∣ f.coeff α - g.coeff α := by
  classical
  choose weight hw using hden
  have hw' (i : I) (j) : weight i j * denominator (x i) j = π ^ loss i := by
    rw [mul_comm, ← hw]
  let n := (∑ i, loss i) + b * (∑ i, α i)
  have hv : π ^ (n + 1) ∣ boxSum α x weight (π ^ b) (f - g) := by
    apply Finset.dvd_sum
    intro t _
    apply dvd_mul_of_dvd_right
    rw [map_sub]
    exact (pow_dvd_pow π hp).trans (hval t)
  have he := box_congruence α x weight hx π b hb loss hw' (f - g)
  have hcancel : π ^ (n + 1) ∣ π ^ n * (f.coeff α - g.coeff α) := by
    simpa only [sub_sub_cancel, MvPolynomial.coeff_sub, n] using dvd_sub hv he
  rw [pow_succ] at hcancel
  exact (mul_dvd_mul_iff_left (pow_ne_zero n hπ)).mp hcancel

omit [IsDomain R] in
/-- Pairwise unit differences give zero loss in that coordinate. -/
theorem unit_separated_denominator {k : ℕ} (x : Fin (k + 1) → R)
    (h : ∀ i j, i ≠ j → IsUnit (x i - x j)) (i : Fin (k + 1)) :
    denominator x i ∣ 1 := by
  apply isUnit_iff_dvd_one.mp
  apply IsUnit.prod_iff.mpr
  intro j hj
  exact h i j (Finset.mem_erase.mp hj).1.symm

/-- For pairwise unit-separated nodes, b times the total exponent plus one
digit suffices. Unit separation also proves distinctness. -/
theorem coefficient_from_separated_box (α : I →₀ ℕ)
    (x : (i : I) → Fin (α i + 1) → R)
    (hunit : ∀ i j k, j ≠ k → IsUnit (x i j - x i k))
    (π : R) (hπ : π ≠ 0) (b : ℕ) (hb : 0 < b) (p : ℕ)
    (hp : b * (∑ i, α i) + 1 ≤ p) (f g : MvPolynomial I R)
    (hval : ∀ t : (i : I) → Fin (α i + 1), π ^ p ∣
      MvPolynomial.eval (fun i => π ^ b * x i (t i)) f -
      MvPolynomial.eval (fun i => π ^ b * x i (t i)) g) :
    π ∣ f.coeff α - g.coeff α := by
  apply coefficient_from_box α x _ π hπ b hb (fun _ => 0) _ p _ f g hval
  · intro i j k hjk
    by_contra hn
    exact (hunit i j k hn).ne_zero (sub_eq_zero.mpr hjk)
  · intro i j
    simpa using unit_separated_denominator (x i) (hunit i) j
  · simpa using hp

/-- The natural projection from precision p to the residue ring. -/
def residueProjection (π : R) (p : ℕ) (hp : 1 ≤ p) :
    (R ⧸ Ideal.span ({π ^ p} : Set R)) →+* (R ⧸ Ideal.span ({π} : Set R)) :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    (by simpa using pow_dvd_pow π hp))

/-- The input polynomials may themselves live over R/(π^p). Agreement
of their values on the actual quotient grid identifies their projected
formal coefficient in R/(π). -/
theorem residue_coefficient_from_box (α : I →₀ ℕ) (x : (i : I) → Fin (α i + 1) → R)
    (hx : ∀ i, Function.Injective (x i)) (π : R) (hπ : π ≠ 0) (b : ℕ) (hb : 0 < b)
    (loss : I → ℕ) (hden : ∀ i j, denominator (x i) j ∣ π ^ loss i)
    (p : ℕ) (hp : (∑ i, loss i) + b * (∑ i, α i) + 1 ≤ p)
    (f g : MvPolynomial I (R ⧸ Ideal.span ({π ^ p} : Set R)))
    (hval : ∀ t : (i : I) → Fin (α i + 1),
      MvPolynomial.eval (fun i => Ideal.Quotient.mk _ (π ^ b * x i (t i))) f =
      MvPolynomial.eval (fun i => Ideal.Quotient.mk _ (π ^ b * x i (t i))) g) :
    residueProjection π p (by omega) (f.coeff α) =
      residueProjection π p (by omega) (g.coeff α) := by
  let J := Ideal.span ({π ^ p} : Set R)
  let proj := Ideal.Quotient.mk J
  obtain ⟨F, rfl⟩ := MvPolynomial.map_surjective proj Ideal.Quotient.mk_surjective f
  obtain ⟨G, rfl⟩ := MvPolynomial.map_surjective proj Ideal.Quotient.mk_surjective g
  have hv (t : (i : I) → Fin (α i + 1)) : π ^ p ∣
      MvPolynomial.eval (fun i => π ^ b * x i (t i)) F -
      MvPolynomial.eval (fun i => π ^ b * x i (t i)) G := by
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
    rw [map_sub, sub_eq_zero]
    simpa only [proj, J, MvPolynomial.eval_map, MvPolynomial.eval₂_comp,
      Function.comp_def] using hval t
  have hc := coefficient_from_box α x hx π hπ b hb loss hden p hp F G hv
  simp only [MvPolynomial.coeff_map, residueProjection, proj, J, Ideal.Quotient.factor_mk]
  apply sub_eq_zero.mp
  rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hc

end Box

end ScaledGridTransfer

#print axioms ScaledGridTransfer.node_monic
#print axioms ScaledGridTransfer.node_degree
#print axioms ScaledGridTransfer.node_eval
#print axioms ScaledGridTransfer.node_eval_zero
#print axioms ScaledGridTransfer.erased_top
#print axioms ScaledGridTransfer.cleared_divided_difference
#print axioms ScaledGridTransfer.cleared_moment
#print axioms ScaledGridTransfer.moment_small

#print axioms ScaledGridTransfer.box_monomial
#print axioms ScaledGridTransfer.box_congruence
#print axioms ScaledGridTransfer.coefficient_from_box

#print axioms ScaledGridTransfer.unit_separated_denominator
#print axioms ScaledGridTransfer.coefficient_from_separated_box
#print axioms ScaledGridTransfer.residue_coefficient_from_box
