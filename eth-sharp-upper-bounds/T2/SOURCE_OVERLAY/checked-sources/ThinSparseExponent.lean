import Paper7.MainSparseCoding
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log

/-! The finite choice test for MAIN's sparsification exponent. A binomial
tilt yields the claimed exponential dependence on sigma without a real
rounding assumption. The final criterion is an integer comparison. -/

namespace ETHSharpOuter.ThinSparse
open Paper7.MainSparse
open scoped BigOperators
def sharpVolume (n r : ℕ) : ℕ := ∑ i ∈ Finset.range (r+1), n.choose i

theorem sharpVolume_tilted_le (n r : ℕ) (hr : r ≤ n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (sharpVolume n r : ℝ) * t ^ r ≤ (1 + t) ^ n := by
  rw [sharpVolume, Nat.cast_sum, Finset.sum_mul, add_comm 1 t, add_pow t 1 n]
  simp only [one_pow, mul_one]
  calc
    _ ≤ ∑ j ∈ Finset.range (r + 1), t ^ j * (n.choose j : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one ht0 ht1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (Nat.cast_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hr _))
      (fun j _ _ => mul_nonneg (pow_nonneg ht0 j) (Nat.cast_nonneg _))

theorem finite_volume (C G n M:ℕ) (cpos:0<C) (gpos:0<G) (mpos:0<M) (gsmall:G≤M) :
    sharpVolume (C*n) (G*n/M)≤4*(4*C*M)^(G*n/M) := by
  let L := G*n/M
  let X := C*M
  have x0 : 0<X := Nat.mul_pos cpos mpos
  have xr : (0:ℝ)<X := by exact_mod_cast x0
  have x1 : (1:ℝ)≤X := by exact_mod_cast x0
  have tn : 0≤(X:ℝ)⁻¹ := inv_nonneg.mpr xr.le
  have tone : (X:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ x1
  have small : L≤C*n := by
    have q : G*n/M≤n := (Nat.div_le_div_right (Nat.mul_le_mul_right n gsmall)).trans_eq (Nat.mul_div_cancel_left n mpos)
    exact q.trans (Nat.le_mul_of_pos_left n cpos)
  have tilt := sharpVolume_tilted_le (C*n) L small (X:ℝ)⁻¹ tn tone
  have exp_upper : (1+(X:ℝ)⁻¹)^(C*n)≤Real.exp ((C*n:ℕ)*(X:ℝ)⁻¹) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (X:ℝ)⁻¹) _
  have less : n≤M*(L+1) := by
    have na : n≤G*n := Nat.le_mul_of_pos_left _ gpos
    have rem := Nat.lt_mul_div_succ (G*n) mpos
    exact na.trans rem.le
  have frac : ((C*n:ℕ):ℝ)*(X:ℝ)⁻¹≤(L+1:ℕ) := by
    rw [←div_eq_mul_inv,div_le_iff₀ xr]
    exact_mod_cast (show C*n≤(L+1)*X by dsimp [X]; nlinarith [Nat.mul_le_mul_left C less])
  have two : Real.exp (1/2) ≤ 2 := by
    calc
      _ ≤ 1/(1-(1/2:ℝ)) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have four : Real.exp 1≤4 := by
    rw [show (1:ℝ)=(1/2)+(1/2) by norm_num, Real.exp_add]
    convert mul_le_mul two two (Real.exp_pos _).le (by norm_num : (0:ℝ)≤2) using 1; norm_num
  have eb : Real.exp ((C*n:ℕ)*(X:ℝ)⁻¹)≤(4:ℝ)^(L+1) := by
    apply (Real.exp_le_exp.mpr frac).trans
    rw [show ((L+1:ℕ):ℝ)=(L+1:ℕ)*(1:ℝ) by simp,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le four _
  have final := (tilt.trans exp_upper).trans eb
  rw [inv_pow] at final
  have clean := (div_le_iff₀ (pow_pos xr L)).mp (by simpa [div_eq_mul_inv] using final :
    (sharpVolume (C*n) L:ℝ)/(X:ℝ)^L≤(4:ℝ)^(L+1))
  have integer : sharpVolume (C*n) L≤4^(L+1)*X^L := by exact_mod_cast clean
  apply integer.trans_eq
  change 4^(L+1)*(C*M)^L=4*(4*C*M)^L
  rw [pow_succ,mul_assoc 4 C M,mul_pow]
  ring

theorem constants_positive (k M:ℕ) (k2:2≤k) : 0<depthConstant k M ∧ 0<rareConstant k := by
  have zero : 0∈Finset.range (k-1) := Finset.mem_range.mpr (by omega)
  have a := Finset.single_le_sum (f := fun i => (3*M)^i) (fun _ _ => Nat.zero_le _) zero
  have b := Finset.single_le_sum (f := fun i => 3^i) (fun _ _ => Nat.zero_le _) zero
  simp only [pow_zero] at a b
  unfold depthConstant rareConstant
  omega

theorem sparsify_exponent {V:Type} [Fintype V] [DecidableEq V] (F:Form V) (k M a d:ℕ)
    (k2:2≤k) (m:2≤M) (den:0<d) (large:rareConstant k≤M) (width:widthAtMost F k)
    (test:rareConstant k*Nat.clog 2 (4*depthConstant k M*M)*d≤a*M) :
    (sparsify F k M).nodes≤4*(depthConstant k M*Fintype.card V+1)*2^(a*Fintype.card V/d) := by
  let n := Fintype.card V
  let C := depthConstant k M
  let G := rareConstant k
  let L := G*n/M
  let H := Nat.clog 2 (4*C*M)
  obtain ⟨c0,g0⟩ := constants_positive k M k2
  have vol := finite_volume C G n M c0 g0 (by omega) large
  have cost := sparsify_nodes F k M m width
  change _≤(C*n+1)*sharpVolume (C*n) L at cost
  have l : L*M≤G*n := Nat.div_mul_le_self .. 
  have bits : H*L≤a*n/d := by
    apply (Nat.le_div_iff_mul_le den).mpr
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<M)
    calc
      _ = (H*d)*(L*M) := by ring
      _ ≤ H*d*(G*n) := Nat.mul_le_mul_left _ l
      _ = (G*H*d)*n := by ring
      _ ≤ (a*M)*n := Nat.mul_le_mul_right _ test
      _ = _ := by ring
  have bnd : (4*C*M)^L≤2^(a*n/d) := by
    calc
      _ ≤ (2^H)^L := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) _) _
      _ = 2^(H*L) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) bits
  apply (cost.trans (Nat.mul_le_mul_left _ vol)).trans
  calc
    _ = 4*(C*n+1)*(4*C*M)^L := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bnd

end ETHSharpOuter.ThinSparse

#print axioms ETHSharpOuter.ThinSparse.finite_volume
#print axioms ETHSharpOuter.ThinSparse.sparsify_exponent
