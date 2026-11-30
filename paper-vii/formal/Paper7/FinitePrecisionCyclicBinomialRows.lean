import Paper7.FinitePrecisionCyclicBinomialWork

/-! One multiplicative binomial update on a real bit-row memory. The returned
integer quotient is exact and its simultaneously computed remainder is zero. -/
namespace Paper7.FinitePrecision.CyclicWork

open NativeBinary WordSimulation.MultiTape Interpreter Flat NormalBarrier.SparseWalshCI.BitRows

def subBase (w : ℕ) := 4*w
def mulBase (w : ℕ) := 6*w+1
def divBase (w : ℕ) := acc (mulBase w) w w + w + 1

def binomialRows (w : ℕ) : List Row :=
  subRows w 0 w (subBase w) (6*w) ++
  mulRows w w (2*w) (subBase w+w) (mulBase w) (divBase w) ++
  PermissionDivisionSweep.rows_ w (acc (mulBase w) w w) (3*w) (divBase w)

theorem binomial_rows_bits (w : ℕ) : (binomialRows w).length≤60*(w+1)^2 := by
  simp only [binomialRows,List.length_append,sub_length,mul_length,divide_length]
  nlinarith

theorem binomial_step_output {c D x j : ℕ} (hx : x<2^c) (hj : j≤D) (go : j<x)
    (m : ℤ → Bool) (w := width c D)
    (ax : view m 0 w=BitStream.low w x []) (aj : view m w w=BitStream.low w j [])
    (aa : view m (2*w) w=BitStream.low w (x.choose j) [])
    (ad : view m (3*w) w=BitStream.low w (j+1) []) (bound : w=width c D := by rfl) :
    let R := rows 0 m (binomialRows w)
    view R (PermissionDivisionSweep.qslot w (divBase w) w) w = BitStream.low w (x.choose (j+1)) [] ∧
    view R (PermissionDivisionSweep.rslot w (divBase w) w) w = BitStream.low w 0 [] := by
  subst w
  let w := width c D
  let u := subBase w
  let d := mulBase w
  let f := divBase w
  let srow := subRows w 0 w u (6*w)
  let mrow := mulRows w w (2*w) (u+w) d f
  let m₁ := rows 0 m srow
  let m₂ := rows 0 m₁ mrow
  have sfit : u+2*w≤6*w := by dsimp [u,subBase];omega
  have left : 0+w≤u := by dsimp [u,subBase];omega
  have right : w+w≤u := by dsimp [u,subBase];omega
  have old₁ : ∀ t:ℕ,t<u → m₁ t=m t := sub_old w 0 w u (6*w) m left sfit
  have gap := word_sub w 0 w u (6*w) m (x : Word w) (j : Word w) left right sfit
    (ax.trans (encode_cast w x).symm) (aj.trans (encode_cast w j).symm)
  rw [←Nat.cast_sub go.le] at gap
  have mleft : 2*w+w≤d := by dsimp [d,mulBase];omega
  have mright : u+w+w≤d := by dsimp [u,d,subBase,mulBase];omega
  have product_ends : acc d w w+w≤f := by dsimp [d,f,divBase];omega
  have coeff₁ : view m₁ (2*w) w=encode w ((x.choose j : ℕ) : Word w) :=
    (below_view m m₁ u (2*w) w old₁ (by dsimp [u,subBase];omega)).trans (aa.trans (encode_cast ..).symm)
  have prod_ := word_mul w (2*w) (u+w) d f m₁ (x.choose j : Word w) ((x-j : ℕ) : Word w)
    mleft mright product_ends coeff₁ gap
  rw [←Nat.cast_mul,encode_cast] at prod_
  have old₂ : ∀ t:ℕ,t<d → m₂ t=m₁ t := mul_old w w (2*w) (u+w) d f m₁ mleft mright product_ends
  have den₁ := (below_view m m₁ u (3*w) w old₁ (by dsimp [u,subBase];omega)).trans ad
  have den₂ := (below_view m₁ m₂ d (3*w) w old₂ (by dsimp [d,mulBase];omega)).trans den₁
  have denfit : 3*w+w≤f := by
    dsimp [d,f,divBase,mulBase,acc]
    nlinarith
  have result := (PermissionDivisionSweep.run_value w (acc d w w) (3*w) f (x.choose j*(x-j)) (j+1) m₂
    (by omega) (numerator_fits hx hj) (denominator_fits hj) product_ends denfit prod_ den₂).2
  rw [←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega),Nat.mul_mod_left] at result
  simpa only [binomialRows,rows_append] using result

end Paper7.FinitePrecision.CyclicWork

#print axioms Paper7.FinitePrecision.CyclicWork.binomial_step_output
#print axioms Paper7.FinitePrecision.CyclicWork.binomial_rows_bits
