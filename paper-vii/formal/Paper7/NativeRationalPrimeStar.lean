import Paper7.NativeRationalPrimeDenominator
import Paper7.FiniteThreshold

namespace Paper7.NativeRationalPrimeStar
open scoped BigOperators

def primesBelow (d:ℕ):Finset ℕ:=(Finset.range (2^d)).filter Nat.Prime
def center (σ:Fin d→Bool):ℚ:=
  if (FiniteThreshold.number σ).Prime then (1:ℚ)/(FiniteThreshold.number σ:ℚ) else 0
def weight (i:Fin (d+1)) (σ:Fin d→Bool):ℚ:=if i.val=0 then center σ else 1

theorem exact_sum (d:ℕ):
    (∑σ:Fin d→Bool,center σ)=reciprocalSum (primesBelow d):=by
  have h:(∑σ:Fin d→Bool,center σ)=
      ∑j:Fin (2^d),if j.val.Prime then (1:ℚ)/(j.val:ℚ) else 0:=by
    apply Fintype.sum_equiv (FiniteThreshold.wordEquiv d)
    intro σ
    rfl
  rw [h,Fin.sum_univ_eq_sum_range (fun j:ℕ=>if j.Prime then (1:ℚ)/(j:ℚ) else 0)]
  simp only [reciprocalSum,primesBelow,Finset.sum_filter]

theorem star_contraction (d:ℕ):
    (∑σ:Fin d→Bool,∏i:Fin (d+1),weight i σ)=reciprocalSum (primesBelow d):=by
  have each (σ:Fin d→Bool):(∏i:Fin (d+1),weight i σ)=center σ:=by
    rw [Fin.prod_univ_succ]
    simp [weight]
  simp only [each,exact_sum]

theorem exact_denominator (d:ℕ):
    (∑σ:Fin d→Bool,∏i:Fin (d+1),weight i σ).den=∏p∈primesBelow d,p:=by
  rw [star_contraction]
  exact denominator _ (fun p hp=>(Finset.mem_filter.mp hp).2)

theorem center_height (σ:Fin d→Bool):
    (center σ).num.natAbs≤2^d ∧ (center σ).den≤2^d:=by
  unfold center
  split_ifs with prime
  · rw [one_div,Rat.inv_natCast_num_of_pos prime.pos,Rat.inv_natCast_den_of_pos prime.pos]
    exact ⟨Nat.one_le_pow d 2 (by decide),(FiniteThreshold.number_lt σ).le⟩
  · simp only [Rat.num_zero,Int.natAbs_zero,Rat.den_zero,Nat.zero_le,true_and]
    exact Nat.one_le_pow d 2 (by decide)

end Paper7.NativeRationalPrimeStar
#print axioms Paper7.NativeRationalPrimeStar.exact_denominator
#print axioms Paper7.NativeRationalPrimeStar.center_height
