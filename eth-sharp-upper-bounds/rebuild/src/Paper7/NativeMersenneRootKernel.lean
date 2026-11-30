import Paper7.NativeMersenneOdd
import Paper7.FinitePrecisionNativeModes

/-! At the genuine chart value ζ=1 the omitted diagonal source value is
an odd rational. Multiplication by its printed period yields the exact
binary order of the numerator amplitude on the entire dyadic grid. -/
noncomputable section
namespace Paper7.NativeMersenne
open FinitePrecision NativeCauchy Polynomial
open scoped BigOperators

theorem diagonal_unit (center t:Word m):oddFraction (probe ℚ center t t 1):=by
  have slope_ : slope t t=1:=by simp [slope]
  simp only [probe,Ring.inverse_eq_inv,slope_,Nat.cast_one,mul_one]
  apply odd_mul (odd_inv (odd_int (denominator_odd_part center)))
  apply odd_prod;intro q h
  have diff:t≠q:=(Finset.mem_erase.mp h).1.symm
  obtain ⟨u,hu⟩:=oddGap_odd diff
  obtain ⟨v,hv⟩:=slope_even diff
  have odd_:Odd (oddGap t q+(slope t q:ℤ)):=by
    refine ⟨u+v,?_⟩;rw [hu,hv];push_cast;ring
  simpa only [Int.cast_add,Int.cast_natCast] using odd_int odd_

def amplitude (center t:Word m):ℚ:=(2:ℚ)^m*probe ℚ center t t 1

theorem amplitude_value (center t:Word m):
    amplitude center t≠0 ∧ padicValRat 2 (amplitude center t)=(m:ℤ):=by
  have hu:=diagonal_unit center t;have pow_: (2:ℚ)^m≠0:=by positivity
  refine ⟨mul_ne_zero pow_ (odd_nonzero hu),?_⟩
  rw [amplitude,padicValRat.mul pow_ (odd_nonzero hu),odd_order hu,add_zero,
    padicValRat.pow (by norm_num: (2:ℚ)≠0),show padicValRat 2 (2:ℚ)=1 from padicValRat.self (p:=2) (by decide),mul_one]

def distance (t d:Word m):ℤ:=gap t d+(2:ℤ)^m

theorem common_numerator (center t d:Word m):
    (distance t d:ℚ)*probe ℚ center t d 1=amplitude center t:=by
  have e:=congrArg (Polynomial.eval (1:ℚ)) (cross_raw center t d t)
  simp only [eval_mul,eval_add,eval_C,eval_X,mul_one,←probe_eval,NativeCauchy.gap,sub_self,
    Int.cast_zero,zero_add,Nat.cast_pow,Nat.cast_ofNat] at e
  simpa only [amplitude,distance,NativeCauchy.gap,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat] using e

theorem odd_gap_content {t d:Word m} (h:Odd (gap t d)):content t d=1:=by
  obtain ⟨v,_,hv⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (content_dvd_period t d)
  by_cases z:v=0
  · simp [hv,z]
  have dv:(2:ℤ)∣(content t d:ℤ):=by
    rw [hv,Nat.cast_pow,Nat.cast_ofNat];exact dvd_pow_self _ z
  have bad:=dv.trans (content_dvd_gap t d)
  obtain ⟨b,hb⟩:=h;omega

theorem printed_mode (center t d:Word (a+1)) (row:Odd (gap t d)) (b:ℕ):
    let dx:ℚ:=(distance t d:ℤ)
    mode center t d 2 b (1:ℚ)=amplitude center t*(2:ℚ)^b*(dx⁻¹)^(b+1):=by
  dsimp only
  have co:=odd_gap_content row
  have odd_:Odd (distance t d):=by
    obtain ⟨u,hu⟩:=row;refine ⟨u+2^a,?_⟩;rw [distance,hu,pow_succ];ring
  have nd:(distance t d:ℚ)≠0:=by exact_mod_cast odd_integer_ne_zero odd_
  have delta:deltaUnit t d (1:ℚ)=(distance t d:ℚ):=by
    simp [deltaUnit,oddGap,slope,co,distance]
  have pr:=common_numerator center t d
  rw [mode,ratio,delta,Ring.inverse_eq_inv,←pr,mul_pow,pow_succ];push_cast
  field_simp

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.amplitude_value
#print axioms Paper7.NativeMersenne.printed_mode
