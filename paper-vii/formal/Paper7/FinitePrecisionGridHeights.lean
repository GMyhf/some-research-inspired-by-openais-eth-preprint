import Paper7.FinitePrecisionIntegerTerms
import Paper7.FinitePrecisionBitStream
import Paper7.GridCNFCircuit
import Mathlib.Algebra.Polynomial.BigOperators

/-! Exact emitted coefficient and a public leaf height for the ordinary
integer grid. The shared power wires are included in the height. -/

namespace Paper7.IntegerGrid

open BitStream TreeDescent Finset
open scoped BigOperators

def node (k:ℕ) (j:Fin k) : ℤ := j.val
def coefficient (k:ℕ) : ℤ := -∑j:Fin k,node k j

theorem actual_coefficient (k:ℕ) (pos:0<k) :
    (GridInterpolation.vanishing (node k)).coeff (k-1)=coefficient k := by
  have c:=Polynomial.prod_X_sub_C_coeff_card_pred (univ:Finset (Fin k)) (node k) (by simpa using pos)
  simpa only [GridInterpolation.vanishing,coefficient,card_univ,Fintype.card_fin] using c

theorem sum_height (k:ℕ) : |coefficient k|≤(k:ℤ)^2 := by
  rw [coefficient,abs_neg]
  calc
    _≤∑j:Fin k,|node k j|:=abs_sum_le_sum_abs ..
    _≤∑_j:Fin k,(k:ℤ):=sum_le_sum (fun j _=>by
      simp only [node,Nat.abs_cast]
      exact_mod_cast j.isLt.le)
    _=_:=by simp [pow_two]

def leafBits (k h:ℕ) := h+(k+2)*addressWidth (k+1)+1

theorem size_lower (k h:ℕ) : (2:ℤ)≤2^leafBits k h :=
  (show (2:ℤ)=2^1 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) (by unfold leafBits;omega))

theorem fits_data (k h:ℕ) (x:ℤ) (hx:|x|≤2^h) : |x|≤2^leafBits k h :=
  hx.trans (pow_le_pow_right₀ (by norm_num) (by unfold leafBits;omega))

theorem fits_base (k:ℕ) : (k:ℤ)≤(2:ℤ)^addressWidth (k+1) := by
  exact_mod_cast (Nat.le_succ k).trans (Nat.le_pow_clog (by decide : 1<2) (k+1))

theorem exponent_le (k h j:ℕ) (hj:j≤k+2) :
    ((2:ℤ)^addressWidth (k+1))^j≤(2:ℤ)^leafBits k h := by
  rw [←pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  unfold leafBits
  have he:=Nat.mul_le_mul_right (addressWidth (k+1)) hj
  rw [Nat.mul_comm (addressWidth (k+1)) j]
  omega

theorem fits_coefficient (k h:ℕ) : |coefficient k|≤(2:ℤ)^leafBits k h :=
  (sum_height k).trans ((pow_le_pow_left₀ (by positivity) (fits_base k) 2).trans (exponent_le k h 2 (by omega)))

theorem fits_power (k h j:ℕ) (a:Fin k) (hj:j≤k+2) :
    |(node k a)^j|≤(2:ℤ)^leafBits k h := by
  rw [abs_pow]
  have hz:|node k a|≤(k:ℤ):=by simp [node]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hz.trans (fits_base k)) _).trans (exponent_le k h j hj)

theorem fits_point (k h:ℕ) (a:Fin k) : |node k a|≤(2:ℤ)^leafBits k h := by
  simpa only [pow_one] using fits_power k h 1 a (by omega)

theorem fits_signed {J:Type} [Fintype J] (s:J→Bool) : |BooleanTop.sign (R:=ℤ) s|=1 := by
  rw [BooleanTop.sign,Finset.abs_prod]
  apply prod_eq_one
  intro j _
  cases s j <;> norm_num

#print axioms actual_coefficient
#print axioms fits_coefficient
#print axioms fits_power

end Paper7.IntegerGrid
