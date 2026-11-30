import Paper7.SampleCurveSharp
import Paper7.FinitePrecisionDigit

/-! The least number of measured values forcing the full binomial or digit price. -/

namespace Paper7.SampleCurve

open Finset
open FinitePrecision PromisePrecision

def ForcingSizes (W p A : ℕ) (f : ℕ → Word p) : Set ℕ :=
  {n | ∃ S ⊆ range (W+1), S.Nonempty ∧ S.card=n ∧
    IsLeast {a | Terminal (raw S) [] p a fun x => f x.val} A}

theorem minimum {W p m : ℕ} (hm : m≤W) (hp : 0<p) :
    IsLeast (ForcingSizes W p (m.factorial.factorization 2) fun x => (x.choose m : Word p)) (m/2+1) := by
  obtain ⟨S,hS,hc,hleast⟩ := (sharp (m:=m) (p:=p) (n:=m/2+1) hm (by omega) (by omega) hp).2
  rw [Nat.add_sub_cancel,full (le_refl m) (le_refl (m/2))] at hleast
  refine ⟨⟨S,hS,card_pos.mp (by omega),hc,hleast⟩,?_⟩
  rintro n ⟨T,_,ht,htn,least⟩
  by_contra! small
  have nonempty := ht.card_pos
  have low := below_full (le_refl m) (show T.card-1 < m/2 by omega)
  exact (not_le.mpr low) (least.2 (upper T p m))

theorem digit_minimum {j w : ℕ} (hj:0<j) (hw:j+1≤w) :
    IsLeast (ForcingSizes (2^w-1) 1 (2^j-1) fun x => ((x.testBit j).toNat:Word 1)) (2^(j-1)+1) := by
  have mfit : 2^j ≤ 2^w-1 := by
    have := Nat.pow_lt_pow_right (by decide : 1<2) (show j<w by omega)
    omega
  have r := minimum (p:=1) mfit (by decide)
  rw [factorial_valuation_two_power] at r
  have hdiv : 2^j/2=2^(j-1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    simp [pow_succ]
  rw [hdiv] at r
  have eqn : (fun x:ℕ => (x.choose (2^j):Word 1)) = fun x => ((x.testBit j).toNat:Word 1) :=
    funext fun x => (ZMod.natCast_eq_natCast_iff _ _ 2).mpr (choose_power_two_digit x j)
  rwa [eqn] at r

#print axioms minimum
#print axioms digit_minimum

end Paper7.SampleCurve
