import Paper7.NativeMersenneRootKernel
import Paper7.NativeMersennePolynomial

/-! On the opposite group the actual pinned bit is chosen from equality
with the selected grid point. All inactive target rows are pinned zero. -/
noncomputable section
namespace Paper7.NativeMersenne
open FinitePrecision NativeCauchy MvPolynomial
open scoped BigOperators

def probeNum (t d:Word m):ℤ:=(slope t d:ℤ)*∏q∈Finset.univ.erase d,(oddGap t q+(slope t q:ℤ))

theorem original_fraction (center t d:Word m):
    probe ℚ center t d 1=(probeNum t d:ℚ)/(oddDen center:ℚ):=by
  simp only [probe,probeNum,Ring.inverse_eq_inv,mul_one,Int.cast_mul,Int.cast_prod,Int.cast_add,Int.cast_natCast,div_eq_mul_inv]
  ring

def pinnedLocal (center t d:Word m):ℚ:=if t=d then probe ℚ center t d 1 else 1-probe ℚ center t d 1

theorem pinned_unit (center t d:Word m):oddFraction (pinnedLocal center t d):=by
  by_cases eq:t=d
  · subst d;simpa only [pinnedLocal,if_pos rfl] using diagonal_unit center t
  obtain ⟨s,hs⟩:=slope_even eq
  obtain ⟨u,hu⟩:=denominator_odd_part center
  let prod_:ℤ:=∏q∈Finset.univ.erase d,(oddGap t q+(slope t q:ℤ))
  have num:probeNum t d=2*(s:ℤ)*prod_:=by simp [probeNum,prod_,hs]
  have h:Odd (oddDen center-probeNum t d):=by
    refine ⟨u-s*prod_,?_⟩;rw [hu,num];ring
  have nn:(oddDen center:ℚ)≠0:=by exact_mod_cast odd_integer_ne_zero (denominator_odd_part center)
  refine ⟨oddDen center-probeNum t d,oddDen center,h,denominator_odd_part center,?_⟩
  rw [pinnedLocal,if_neg eq,original_fraction];push_cast;field_simp

def complementaryRows {Z J H:Type*} [Fintype Z] [Fintype J] [Fintype H] (center t:Word m)
    (other:H→Word m) (unusedMode:J→Z→ℚ):MvPolynomial Z ℚ:=
    C (∏h,pinnedLocal center t (other h))*∏i,((1:MvPolynomial Z ℚ)-∑b,C (unusedMode i b)*X b)

theorem complementary_constant {Z J H:Type*} [Fintype Z] [Fintype J] [Fintype H] (center t:Word m)
    (other:H→Word m) (unusedMode:J→Z→ℚ):
    constantCoeff (complementaryRows center t other unusedMode)=∏h,pinnedLocal center t (other h):=by
  simp [complementaryRows]

theorem complementary_odd {Z J H:Type*} [Fintype Z] [Fintype J] [Fintype H] (center t:Word m)
    (other:H→Word m) (unusedMode:J→Z→ℚ):
    oddFraction (constantCoeff (complementaryRows center t other unusedMode)):=by
  rw [complementary_constant];apply odd_prod;intro h _;exact pinned_unit .. 

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.complementary_odd
