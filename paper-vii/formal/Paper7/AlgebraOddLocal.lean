import Paper7.FinitePrecisionNativeCrossing
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Finite two-adic denominator budgets as membership in the actual
odd-localized rational order used by the source. -/

namespace Paper7.NativeIntegral

open NativeCauchy TruncatedProbeMenu Polynomial Finset
open scoped Polynomial BigOperators

noncomputable abbrev O : Subring ℚ := rationalMap.range

theorem of_val {x:ℚ} (h:0≤padicValRat 2 x) : x∈O := by
  have oddDen : ¬2∣x.den := by
    intro hd
    have nd : ¬2∣x.num.natAbs := by
      intro hn
      have hcross:=Nat.dvd_gcd hn hd
      rw [x.reduced.gcd_eq_one] at hcross
      omega
    have e:=one_le_padicValNat_of_dvd x.den_ne_zero hd
    change 0≤(padicValNat 2 x.num.natAbs:ℤ)-(padicValNat 2 x.den:ℤ) at h
    rw [padicValNat.eq_zero_of_not_dvd nd] at h
    omega
  let d : oddDenominators := ⟨(x.den:ℤ),by change x.den.Coprime 2; exact (Nat.prime_two.coprime_iff_not_dvd.mpr oddDen).symm⟩
  refine ⟨IsLocalization.mk' Base x.num d,?_⟩
  have eqn:=congrArg rationalMap (IsLocalization.mk'_spec Base x.num d)
  simp only [map_mul,eq_intCast,map_intCast,d,map_natCast] at eqn
  apply (mul_left_inj' (show (x.den:ℚ)≠0 by exact_mod_cast x.den_ne_zero)).mp
  simpa only [Rat.mul_den_eq_num] using eqn

theorem clear {x:ℚ} {b:ℕ} (h:-(b:ℤ)≤padicValRat 2 x) : (2:ℚ)^b*x∈O := by
  by_cases z:x=0
  · simp [z]
  · apply of_val
    rw [padicValRat.mul (by positivity) z,padicValRat.pow (by norm_num : (2:ℚ)≠0),
      show padicValRat 2 (2:ℚ)=1 from padicValRat.self (p:=2) (by decide)]
    omega

theorem scaled_eval {s:ℕ} (h:ℕ) (P:Base[X]) (deg:P.natDegree<s) (t:ℤ) :
    (2:ℚ)^(h*s)*(P.map rationalMap).eval ((t:ℚ)/(2:ℚ)^h)∈O := by
  rw [eval_eq_sum_range' (by exact (natDegree_map_le.trans_lt deg) : (P.map rationalMap).natDegree<s),mul_sum]
  apply O.sum_mem;intro j hj
  have le := Nat.mul_le_mul_left h (mem_range.mp hj).le
  have scale : (2:ℚ)^(h*s)*((t:ℚ)/(2:ℚ)^h)^j=(2:ℚ)^(h*s-h*j)*(t:ℚ)^j := by
    rw [div_pow,←pow_mul,show (2:ℚ)^(h*s)=2^(h*s-h*j)*2^(h*j) by rw [←pow_add,Nat.sub_add_cancel le]]
    field_simp
  rw [coeff_map]
  have eq : (2:ℚ)^(h*s)*(rationalMap (P.coeff j)*((t:ℚ)/(2:ℚ)^h)^j)=
      rationalMap (P.coeff j)*((2:ℚ)^(h*s-h*j)*(t:ℚ)^j) := by rw [←scale];ring
  rw [eq]
  apply O.mul_mem ⟨_,rfl⟩
  exact O.mul_mem (O.pow_mem (show (2:ℚ)∈O from ⟨(2:Base),map_natCast rationalMap 2⟩) _) (O.pow_mem (show (t:ℚ)∈O from ⟨(t:Base), map_intCast rationalMap t⟩) _)

#print axioms of_val
#print axioms clear
#print axioms scaled_eval

end Paper7.NativeIntegral
