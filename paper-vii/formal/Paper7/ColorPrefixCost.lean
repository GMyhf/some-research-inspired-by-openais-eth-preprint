import Paper7.ColorNetwork
import Paper7.FiniteThreshold
import Mathlib.Data.Nat.Log

namespace Paper7.ColorPrefix

open scoped BigOperators
open GadgetTabulation

variable {R : Type} [CommRing R]

def colorCode (q : ℕ) : Fin q → Assignment (Nat.clog 2 q) :=
  fun a => FiniteThreshold.digits (Nat.clog 2 q) a.val

theorem colorCode_injective (q : ℕ) : Function.Injective (colorCode q) := by
  intro a c h
  apply Fin.ext
  have he := congrArg FiniteThreshold.number h
  rw [colorCode,FiniteThreshold.number_digits _ _ (a.isLt.trans_le (Nat.le_pow_clog (by decide) q)),
    colorCode,FiniteThreshold.number_digits _ _ (c.isLt.trans_le (Nat.le_pow_clog (by decide) q))] at he
  exact he

theorem dyadic_alphabet (q : ℕ) (hq : 0<q) : 2^(Nat.clog 2 q)≤2*q := by
  by_cases h : q=1
  · simp [h]
  · have hq2 : 2≤q := by omega
    have hb := Nat.clog_pos (by decide : 1<2) hq2
    have hp := Nat.pow_pred_clog_lt_self (by decide : 1<2) hq2
    have he : (Nat.clog 2 q).pred+1=Nat.clog 2 q := Nat.succ_pred_eq_of_pos hb
    have hm := Nat.mul_lt_mul_of_pos_right hp (by decide : 0<2)
    rw [← pow_succ,he] at hm
    omega

theorem logarithmic_build (q : ℕ) (hq : 0<q) :
    (build (R:=R) (Nat.clog 2 q)).gates≤8*q := by
  have hc := cost (R:=R) (Nat.clog 2 q)
  have hb : Nat.clog 2 q≤2^(Nat.clog 2 q) := Nat.le_of_lt Nat.lt_two_pow_self
  have hq' := dyadic_alphabet q hq
  rw [pow_succ] at hc
  omega

theorem linear_table_cost (d q : ℕ) (hq : 0<q) :
    (localCircuit (R:=R) d (Nat.clog 2 q) q (colorCode q)).gates≤(9*d+2)*q^d := by
  have hc := local_cost (R:=R) d (Nat.clog 2 q) q (colorCode q)
  have hp := cost (R:=R) (Nat.clog 2 q)
  have hb := logarithmic_build (R:=R) q hq
  by_cases hd : d=0
  · subst d
    simp only [Nat.zero_mul,Nat.mul_zero,Nat.pow_zero,zero_add,mul_one,add_zero] at hc ⊢
    exact hc.le
  have hqd : q≤q^d := by
    have hh := Nat.pow_le_pow_right hq (by omega : 1≤d)
    simpa only [pow_one] using hh
  nlinarith

theorem network_table_cost {V : Type} [Fintype V] (d : V → ℕ) (q Δ : ℕ)
    (hq : 0<q) (hd : ∀ v, d v≤Δ) :
    (∑ v, (localCircuit (R:=R) (d v) (Nat.clog 2 q) q (colorCode q)).gates)≤
      (9*Δ+2)*(∑ v, q^(d v)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  have hv := hd v
  apply (linear_table_cost (R:=R) (d v) q hq).trans
  exact Nat.mul_le_mul_right _ (by omega)

#print axioms colorCode_injective
#print axioms dyadic_alphabet
#print axioms logarithmic_build
#print axioms linear_table_cost
#print axioms network_table_cost

end Paper7.ColorPrefix
