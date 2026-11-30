import Paper7.AlgebraWordANF
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde

/-! Concrete binary word masks: the Lucas product, the addition
convolution including carry bits, adequate precision, and the exact shift. -/

namespace Paper7.SignalPrice.Word

open Finset MaskRank
open scoped BigOperators

noncomputable def chi (d x : ℕ) : F₂ := by
  classical exact if ∀j,d.testBit j=true → x.testBit j=true then 1 else 0

private theorem digit_factor (x d j : ℕ) :
    (((x/2^j%2).choose (d/2^j%2):ℕ):F₂)=if d.testBit j=true → x.testBit j=true then 1 else 0 := by
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  generalize hx : x/2^j%2=a
  generalize hd : d/2^j%2=b
  have ha : a<2 := hx ▸ Nat.mod_lt _ (by decide)
  have hb : b<2 := hd ▸ Nat.mod_lt _ (by decide)
  interval_cases a <;> interval_cases b <;> decide

theorem binomial_mask (d x : ℕ) : ((x.choose d:ℕ):F₂)=chi d x := by
  classical
  let k := x+d+1
  have hx : x<2^k := lt_trans (by dsimp [k]; omega) k.lt_two_pow_self
  have hd : d<2^k := lt_trans (by dsimp [k]; omega) k.lt_two_pow_self
  have hh := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr (Choose.lucas_theorem_nat (p:=2) hx hd)
  rw [Nat.cast_prod] at hh
  rw [hh]
  simp_rw [digit_factor]
  unfold chi
  by_cases h : ∀j,d.testBit j=true → x.testBit j=true
  · rw [if_pos h]
    exact prod_eq_one fun i _ => if_pos (h i)
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j,hj,hn⟩ := h
    have hjk : j<k := by
      by_contra! bad
      have hz := Nat.testBit_lt_two_pow (hd.trans_le (Nat.pow_le_pow_right (by decide) bad))
      simp [hz] at hj
    exact prod_eq_zero (mem_range.mpr hjk) (if_neg (fun hit => hn (hit hj)))

/-- All carries in the ordinary integer sum are included. -/
theorem addition (d x y : ℕ) : chi d (x+y)=∑z∈Finset.antidiagonal d,chi z.1 x*chi z.2 y := by
  simp_rw [←binomial_mask]
  rw [Nat.add_choose_eq,Nat.cast_sum]
  simp

/-- Reducing a working word modulo 2^P keeps every supplied mask below
that precision. -/
theorem truncate {P d : ℕ} (hd : d<2^P) (x : ℕ) : chi d (x%2^P)=chi d x := by
  classical
  apply if_congr ?_ rfl rfl
  constructor
  · intro h j hj
    have H := h j hj
    simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true] at H
    exact H.2
  · intro h j hj
    have jP : j<P := by
      by_contra! bad
      rw [Nat.testBit_lt_two_pow (hd.trans_le (Nat.pow_le_pow_right (by decide) bad))] at hj
      contradiction
    simp [Nat.testBit_mod_two_pow,jP,h j hj]

/-- Moving a mask to its original positions before a public binary shift.
The identity holds even for the floor quotient; exact division is its
restriction to the divisible inputs. -/
theorem shifted (d x b : ℕ) : chi d (x/2^b)=chi (2^b*d) x := by
  classical
  apply if_congr ?_ rfl rfl
  constructor
  · intro h j hj
    rw [Nat.testBit_two_pow_mul,Bool.and_eq_true,decide_eq_true_eq] at hj
    have h' := h (j-b) hj.2
    rwa [Nat.testBit_div_two_pow,Nat.sub_add_cancel hj.1] at h'
  · intro h j hj
    rw [Nat.testBit_div_two_pow]
    apply h
    simp [Nat.testBit_two_pow_mul,hj]

noncomputable def wordDigits (P x : ℕ) : Finset (Fin P) := univ.filter fun j => x.testBit j.val=true

theorem finite_mask {P d : ℕ} (hd : d<2^P) (x : ℕ) :
    mask (wordDigits P d) (wordDigits P x)=chi d x := by
  classical
  apply if_congr ?_ rfl rfl
  constructor
  · intro h j hj
    have jP : j<P := by
      by_contra! bad
      rw [Nat.testBit_lt_two_pow (hd.trans_le (Nat.pow_le_pow_right (by decide) bad))] at hj
      contradiction
    exact (mem_filter.mp (h (a:=⟨j,jP⟩) (mem_filter.mpr ⟨mem_univ _,hj⟩))).2
  · intro h j hj
    exact mem_filter.mpr ⟨mem_univ _,h j.val (mem_filter.mp hj).2⟩

#print axioms binomial_mask
#print axioms addition
#print axioms truncate
#print axioms shifted
#print axioms finite_mask

end Paper7.SignalPrice.Word
