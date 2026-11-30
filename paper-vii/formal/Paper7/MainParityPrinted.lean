import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! MAIN's printed Beigel–Tarui complement and its actual monic quadratic
expansion. Each positive precision is represented as d+1. -/

namespace Paper7.MainParity
open scoped BigOperators Polynomial PowerSeries
open Polynomial

noncomputable def inversePart (d : ℕ) : ℤ[X] :=
  PowerSeries.trunc (d+1) (PowerSeries.invOneSubPow ℤ (d+1)).val

noncomputable def printed (d : ℕ) : ℤ[X] := (1-X)^(d+1)*inversePart d

theorem inversePart_coeff (d j : ℕ) : (inversePart d).coeff j=
    if j<d+1 then ((d+j).choose j : ℤ) else 0 := by
  rw [inversePart,PowerSeries.coeff_trunc,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk,Nat.choose_symm_add]

theorem printed_formula (d : ℕ) (y : ℤ) : (printed d).eval y =
    (1-y)^(d+1)*∑ j∈Finset.range (d+1), ((d+j).choose j:ℤ)*y^j := by
  rw [printed,eval_mul,eval_pow,eval_sub,eval_one,eval_X]
  congr 1
  change (inversePart d).eval₂ (RingHom.id ℤ) y=_
  rw [inversePart,PowerSeries.eval₂_trunc_eq_sum_range,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  apply Finset.sum_congr rfl
  intro j _
  simp [Nat.choose_symm_add (a := d) (b := j)]

theorem vanishes_at_zero (d : ℕ) : (X:ℤ[X])^(d+1)∣printed d-1 := by
  let u := PowerSeries.invOneSubPow ℤ (d+1)
  have hi : (1-PowerSeries.X : ℤ⟦X⟧)^(d+1)*u.val=1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact u.inv_val
  have he : PowerSeries.trunc (d+1) (printed d : ℤ⟦X⟧)=1 := by
    simp only [printed,inversePart,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_X,
      PowerSeries.trunc_mul_trunc]
    rw [hi,PowerSeries.trunc_one]
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  have h := congrArg (fun p : ℤ[X] => p.coeff j) he
  simp only [PowerSeries.coeff_trunc,if_pos hj,Polynomial.coeff_coe] at h
  rw [coeff_sub,h,sub_self]

theorem modular_value (d : ℕ) (y : ℤ) :
    (printed d).eval y ≡ (if 2∣y then 1 else 0) [ZMOD (2:ℤ)^(d+1)] := by
  split
  · rename_i even
    have h := map_dvd (evalRingHom y) (vanishes_at_zero d)
    simp only [map_pow,coe_evalRingHom,eval_X,eval_sub,eval_one] at h
    exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ((pow_dvd_pow_of_dvd even _).trans h))
  · rename_i odd
    have he : (2:ℤ)∣1-y := by omega
    rw [Int.modEq_zero_iff_dvd,printed_formula]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd he _) _

theorem printed_degree (d : ℕ) : (printed d).natDegree<2*(d+1) := by
  have hp : ((1-X:ℤ[X])^(d+1)).natDegree≤d+1 :=
    (natDegree_pow_le_of_le _ ((natDegree_sub_le _ _).trans (by simp))).trans_eq (Nat.mul_one _)
  have hi := PowerSeries.natDegree_trunc_lt (PowerSeries.invOneSubPow ℤ (d+1)).val d
  change (inversePart d).natDegree<d+1 at hi
  exact natDegree_mul_le.trans_lt (by omega)

noncomputable def h : ℤ[X] := X*(X-C 1)

theorem h_monic : h.Monic := monic_X.mul (monic_X_sub_C _)

theorem h_degree : h.natDegree=2 := by
  rw [h,monic_X.natDegree_mul (monic_X_sub_C _),natDegree_X,natDegree_X_sub_C]

theorem h_even (y : ℤ) : (2:ℤ)∣h.eval y := by
  have H := Int.two_dvd_mul_add_one (y-1)
  simpa [h,eval_mul,eval_sub,mul_comm] using H

noncomputable def digit (p : ℤ[X]) : ℕ→ℤ[X]
  | 0 => p %ₘ h
  | j+1 => digit (p /ₘ h) j

theorem digit_degree (p : ℤ[X]) (j : ℕ) : (digit p j).natDegree≤1 := by
  induction j generalizing p with
  | zero =>
    by_cases hz : p %ₘ h=0
    · simp [digit,hz]
    · have H := (natDegree_lt_iff_degree_lt hz).mpr (by
        simpa [degree_eq_natDegree h_monic.ne_zero,h_degree] using degree_modByMonic_lt p h_monic)
      exact Nat.le_of_lt_succ H
  | succ j ih => exact ih _

theorem digit_reconstruct (p : ℤ[X]) (ell : ℕ) (small : p=0 ∨ p.natDegree<2*ell) :
    ∑ j∈Finset.range ell, digit p j*h^j=p := by
  induction ell generalizing p with
  | zero => simp_all
  | succ n ih =>
    have hq : p /ₘ h=0 ∨ (p /ₘ h).natDegree<2*n := by
      by_cases hz : p=0
      · left; simp [hz]
      · have hd := small.resolve_left hz
        by_cases hn : n=0
        · subst n
          left
          apply (divByMonic_eq_zero_iff h_monic).2
          rw [degree_eq_natDegree hz,degree_eq_natDegree h_monic.ne_zero,h_degree]
          exact WithBot.coe_lt_coe.mpr (by omega)
        · right; rw [natDegree_divByMonic _ h_monic,h_degree]; omega
    rw [Finset.sum_range_succ']
    simp only [digit,pow_zero,mul_one,pow_succ]
    calc
      (∑ i∈Finset.range n, digit (p /ₘ h) i*(h^i*h))+p %ₘ h =
          (∑ i∈Finset.range n, digit (p /ₘ h) i*h^i)*h+p %ₘ h := by simp [Finset.sum_mul,mul_assoc]
      _ = p := by rw [ih _ hq,add_comm,mul_comm,modByMonic_add_div _ h_monic]

theorem printed_digit_reconstruct (d : ℕ) :
    ∑ j∈Finset.range (d+1), digit (printed d) j*h^j=printed d :=
  digit_reconstruct _ _ (Or.inr (printed_degree d))

theorem printed_three_at_two : (printed 2).eval 2= -31 := by
  rw [printed_formula]
  norm_num [Finset.sum_range_succ,Nat.choose]

end Paper7.MainParity

#print axioms Paper7.MainParity.modular_value
#print axioms Paper7.MainParity.printed_digit_reconstruct
#print axioms Paper7.MainParity.printed_three_at_two
