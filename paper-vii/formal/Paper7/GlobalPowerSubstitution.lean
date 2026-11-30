import Paper7.BooleanMultilinear
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Nat.Log

/-! The formal coefficient effect of the original GB2 power substitution,
over every commutative coefficient ring, with no degree bound on the
original polynomial.
-/
namespace Paper7.GlobalPower
open scoped BigOperators Classical
open MvPolynomial

variable {I R : Type*} [Fintype I] [CommRing R]

theorem expanded_monomial (e : ℕ) (d : I →₀ ℕ) (r : R) :
    expand e (monomial d r) = monomial (e • d) r := by
  change eval₂ C (fun i => X i ^ e) (monomial d r) = _
  rw [eval₂_monomial, monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Finsupp.smul_apply, smul_eq_mul, pow_mul]

theorem scaled_sum (e : ℕ) (d : I →₀ ℕ) :
    (e • d).sum (fun _ k => k) = e * d.sum (fun _ k => k) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem coefficient_zero (P : MvPolynomial I R) (e : ℕ) (d : I →₀ ℕ)
    (positive : 0 < d.sum (fun _ k => k)) (small : d.sum (fun _ k => k) < e) :
    coeff d (expand e P) = 0 := by
  rw [← P.support_sum_monomial_coeff, map_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro u _
  rw [expanded_monomial, coeff_monomial]
  apply if_neg
  intro eq
  have h := scaled_sum e u
  rw [eq] at h
  have nonzero : 0 < u.sum (fun _ k => k) := by
    by_contra! zero
    have z : u.sum (fun _ k => k) = 0 := by omega
    simp [z] at h
    omega
  have bound : e ≤ e*u.sum (fun _ k => k) := by
    simpa using Nat.mul_le_mul_left e nonzero
  omega

theorem homogeneous_zero (P : MvPolynomial I R) (e k : ℕ) (hk : 0 < k) (hke : k < e) :
    homogeneousComponent k (expand e P) = 0 := by
  ext d
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with hd
  · have eq : d.sum (fun _ k => k) = k := hd
    exact coefficient_zero P e d (by omega) (by omega)
  · rfl

def rounds (D : ℕ) := Nat.clog 2 (D+1)

theorem rounds_large (D : ℕ) : D < 2^(rounds D) := by
  have h : D+1 ≤ 2^(Nat.clog 2 (D+1)) :=
    (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self D) h

theorem killed (P : MvPolynomial I R) (D k : ℕ) (hk : 0 < k) (hD : k ≤ D) :
    homogeneousComponent k (expand (2^(rounds D)) P) = 0 :=
  homogeneous_zero P _ k hk (hD.trans_lt (rounds_large D))

theorem boolean_power (b : ℕ) (x : Bool) :
    (BooleanSection.bitValue (R:=R) x)^(2^b) = BooleanSection.bitValue x := by
  cases x <;> simp [BooleanSection.bitValue]

omit [Fintype I] in
theorem expand_boolean (P : MvPolynomial I R) (b : ℕ) (x : I → Bool) :
    eval (fun i => BooleanSection.bitValue (x i)) (expand (2^b) P) =
      eval (fun i => BooleanSection.bitValue (x i)) P := by
  let φ := (eval (fun i => BooleanSection.bitValue (R:=R) (x i))).comp
    (expand (2^b)).toRingHom
  have same : φ = eval (fun i => BooleanSection.bitValue (R:=R) (x i)) := by
    apply ringHom_ext
    · intro r
      simp [φ]
    · intro i
      simp [φ, boolean_power]
  exact congrArg (fun f : MvPolynomial I R →+* R => f P) same

#print axioms killed
#print axioms expand_boolean
end Paper7.GlobalPower
