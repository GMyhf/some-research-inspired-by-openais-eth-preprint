import Paper7.NativeRationalCommonDenominator
import Paper7.NativeRationalApproximation

namespace Paper7.NativeRational
open scoped BigOperators

theorem absolute_le_numerator (q:ℚ):|q|≤(q.num.natAbs:ℚ):=by
  have den:(1:ℚ)≤(q.den:ℚ):=by exact_mod_cast q.den_pos
  calc
    |q|=|(q.num:ℚ)/(q.den:ℚ)|:=congrArg abs (Rat.num_div_den q).symm
    _=(q.num.natAbs:ℚ)/(q.den:ℚ):=by
      rw [abs_div,abs_of_nonneg (show (0:ℚ)≤(q.den:ℚ) from Nat.cast_nonneg _),←Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    _≤(q.num.natAbs:ℚ):=div_le_self (Nat.cast_nonneg _) den

theorem original_absolute (deg b:Fin v→ℕ) (q:(i:Fin v)→(Fin (deg i)→Bool)→ℚ)
    (port:(i:Fin v)→(Fin M→Bool)→(Fin (deg i)→Bool))
    (nb:∀i a,(q i a).num.natAbs≤2^(b i)):
    |∑s:Fin M→Bool,∏i,q i (port i s)|≤(2:ℚ)^(M+∑i,b i):=by
  classical
  have each (s:Fin M→Bool):|∏i,q i (port i s)|≤(2:ℚ)^(∑i,b i):=by
    rw [Finset.abs_prod,←Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun i _=>abs_nonneg _)
    intro i _
    apply (absolute_le_numerator _).trans
    exact_mod_cast nb i (port i s)
  calc
    |∑s:Fin M→Bool,∏i,q i (port i s)|≤∑s:Fin M→Bool,|∏i,q i (port i s)|:=Finset.abs_sum_le_sum_abs ..
    _≤∑_:Fin M→Bool,(2:ℚ)^(∑i,b i):=Finset.sum_le_sum (fun s _=>each s)
    _=(2:ℚ)^M*(2:ℚ)^(∑i,b i):=by simp
    _=(2:ℚ)^(M+∑i,b i):=(pow_add _ _ _).symm

def unknownHeight (M δ H:ℕ):ℕ:=M+(1+2^δ)*H+2

theorem original_unknown_height (deg b:Fin v→ℕ) (q:(i:Fin v)→(Fin (deg i)→Bool)→ℚ)
    (port:(i:Fin v)→(Fin M→Bool)→(Fin (deg i)→Bool)) (δ:ℕ)
    (degree:∀i,deg i≤δ) (nb:∀i a,(q i a).num.natAbs≤2^(b i)) (db:∀i a,(q i a).den≤2^(b i)):
    let Z:=∑s:Fin M→Bool,∏i,q i (port i s)
    Z.num.natAbs≤2^unknownHeight M δ (∑i,b i) ∧ Z.den≤2^unknownHeight M δ (∑i,b i):=by
  classical
  let Z:=∑s:Fin M→Bool,∏i,q i (port i s)
  let H:=∑i,b i
  change Z.num.natAbs≤2^unknownHeight M δ H ∧ Z.den≤2^unknownHeight M δ H
  have den:Z.den≤2^((2^δ)*H):=
    (Nat.le_of_dvd (commonDen_positive deg q) (original_denominator deg q port)).trans
      (commonDen_degree_height deg b q δ degree db)
  have mag:|Z|≤(2:ℚ)^(M+H):=original_absolute deg b q port nb
  have numId:(Z.num.natAbs:ℚ)=|Z| *(Z.den:ℚ):=by
    have dq:(Z.den:ℚ)≠0:=by exact_mod_cast Z.den_ne_zero
    have h:=congrArg abs ((div_eq_iff dq).mp (Rat.num_div_den Z))
    rw [abs_mul,abs_of_nonneg (show (0:ℚ)≤(Z.den:ℚ) from Nat.cast_nonneg _),←Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at h
    exact h
  have num:Z.num.natAbs≤2^(M+(1+2^δ)*H):=by
    have bound:(Z.num.natAbs:ℚ)≤(2:ℚ)^(M+(1+2^δ)*H):=by
      rw [numId]
      calc
        |Z| *(Z.den:ℚ)≤(2:ℚ)^(M+H)*(2:ℚ)^((2^δ)*H):=
          mul_le_mul mag (by exact_mod_cast den) (Nat.cast_nonneg _) (by positivity)
        _=(2:ℚ)^(M+(1+2^δ)*H):=by rw [←pow_add];congr 1;ring
    exact_mod_cast bound
  constructor
  · exact num.trans (Nat.pow_le_pow_right (by decide) (by unfold unknownHeight;omega))
  · apply den.trans
    apply Nat.pow_le_pow_right (by decide)
    unfold unknownHeight
    nlinarith

end Paper7.NativeRational
#print axioms Paper7.NativeRational.original_unknown_height
