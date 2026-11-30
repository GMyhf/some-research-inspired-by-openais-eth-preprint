import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The exact characteristic-zero alternative to the printed modular factor.
The degree s is forced by its values on all s+1 possible monomial counts. -/

namespace Paper7.MainExactParity
open scoped BigOperators Polynomial
open Polynomial

def scalar (j : ℕ) : ℚ := (-2:ℚ)^j/(2*(j.factorial:ℚ))

theorem scalar_ne (j : ℕ) : scalar j≠0 := by
  unfold scalar
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (by norm_num) (by positivity))

noncomputable def indicator : ℕ→ℚ[X]
  | 0 => 1
  | s+1 => indicator s+C (scalar (s+1))*descPochhammer ℚ (s+1)

theorem indicator_degree (s : ℕ) : (indicator s).natDegree=s := by
  induction s with
  | zero => simp [indicator]
  | succ s ih =>
    have eq : (C (scalar (s+1))*descPochhammer ℚ (s+1)).natDegree=s+1 := by
      rw [natDegree_C_mul (scalar_ne _),descPochhammer_natDegree]
    rw [indicator,natDegree_add_eq_right_of_natDegree_lt (by rw [ih,eq]; omega),eq]

theorem doubled_eval (s u : ℕ) : 2*(indicator s).eval (u:ℚ) =
    1 + ∑ j∈Finset.range (s+1), (-2:ℚ)^j * (u.choose j:ℚ) := by
  induction s with
  | zero => simp [indicator]; norm_num
  | succ s ih =>
    rw [indicator,eval_add,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_add,ih,Finset.sum_range_succ (n := s+1)]
    have hn : (((s+1).factorial:ℕ):ℚ)≠0 := by positivity
    unfold scalar
    field_simp
    ring

theorem indicator_values (s u : ℕ) (hu : u≤s) :
    (indicator s).eval (u:ℚ)=(1+(-1:ℚ)^u)/2 := by
  have hi := doubled_eval s u
  have sm : (∑ j∈Finset.range (s+1), (-2:ℚ)^j*(u.choose j:ℚ)) =
      ∑ j∈Finset.range (u+1), (-2:ℚ)^j*(u.choose j:ℚ) := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hu))
    intro j _ hj
    have hj' : u<j := by simp only [Finset.mem_range] at hj; omega
    simp [Nat.choose_eq_zero_of_lt hj']
  have bin := add_pow (-2:ℚ) 1 u
  norm_num only at bin
  simp only [one_pow,mul_one] at bin
  rw [sm,←bin] at hi
  linarith

theorem indicator_minimal (s : ℕ) (q : ℚ[X]) (hq : ∀ u≤s, q.eval (u:ℚ)=(1+(-1:ℚ)^u)/2) :
    s≤q.natDegree := by
  classical
  by_contra! sl
  have neq : q-indicator s≠0 := by
    intro h
    have H := congrArg natDegree (sub_eq_zero.mp h)
    rw [indicator_degree] at H
    omega
  let A := (Finset.range (s+1)).image (fun u : ℕ => (u:ℚ))
  have bound := card_le_degree_of_subset_roots (p := q-indicator s) (Z := A) (by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    have us : u≤s := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    exact (mem_roots neq).mpr (by rw [IsRoot,eval_sub,hq u us,indicator_values s u us,sub_self]))
  have ha : A.card=s+1 := by unfold A; rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]
  have hd := natDegree_sub_le q (indicator s)
  rw [indicator_degree,max_eq_right sl.le] at hd
  omega

end Paper7.MainExactParity

#print axioms Paper7.MainExactParity.indicator_values
#print axioms Paper7.MainExactParity.indicator_minimal
