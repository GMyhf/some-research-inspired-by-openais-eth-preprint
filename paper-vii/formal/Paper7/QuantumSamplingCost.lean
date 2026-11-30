import Paper7.QuantumFairMass
import Mathlib.Analysis.SpecificLimits.Normed

/-! The expected number of fair reads and every polynomial comparison
charge follow from the actual one-cell continuation probability. -/
noncomputable section
namespace Paper7.QuantumSamplingCost
open QuantumDyadic QuantumSurd Finset
open scoped BigOperators
def extra (p a:Pair) (t:ℕ):ℝ:=share p a t .more
theorem bound (p a:Pair) (pos:0<value p) (t:ℕ):0≤extra p a t ∧ extra p a t≤(1/2:ℝ)^t:=
  ⟨positive_share ..,excess p a pos t⟩
theorem reads (p a:Pair) (pos:0<value p):Summable (extra p a) ∧ (∑'t,extra p a t)≤2:=by
  have geo:Summable (fun t:ℕ=>(1/2:ℝ)^t):=summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have sum_:Summable (extra p a):=Summable.of_nonneg_of_le (fun t=>(bound p a pos t).1) (fun t=>(bound p a pos t).2) geo
  refine ⟨sum_,(sum_.tsum_le_tsum (fun t=>(bound p a pos t).2) geo).trans_eq ?_⟩
  rw [tsum_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num)];norm_num
theorem moment (d:ℕ):Summable (fun t:ℕ=>(t:ℝ)^d*(1/2:ℝ)^t):=
  summable_pow_mul_geometric_of_norm_lt_one d (by norm_num)
theorem charged (d:ℕ):∃c:ℝ,0≤c ∧ ∀(p a:Pair),0<value p→∀L:ℕ,
    Summable (fun t:ℕ=>(((L:ℝ)+1+t)^d)*extra p a t) ∧
    (∑' t:ℕ,(((L:ℝ)+1+t)^d)*extra p a t)≤c*((L:ℝ)+1)^d:=by
  let g:ℕ→ℝ:=fun t=>(t:ℝ)^d*(1/2:ℝ)^t
  let base:ℕ→ℝ:=fun t=>(1/2:ℝ)^t
  have sg:Summable g:=moment d
  have sb:Summable base:=summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let c:ℝ:=2^d*(∑' t,(g t+base t))
  have sc:0≤c:=mul_nonneg (by positivity) (tsum_nonneg (fun t=>by dsimp [g,base];positivity))
  refine ⟨c,sc,?_⟩;intro p a pos L
  let l:ℝ:=(L:ℝ)+1;have lpos:1≤l:=by dsimp [l];linarith [Nat.cast_nonneg (α:=ℝ) L]
  let f:=fun t:ℕ=>(l+t)^d*extra p a t
  let major:=fun t:ℕ=>(2^d*l^d)*(g t+base t)
  have big:Summable major:=(sg.add sb).mul_left _
  have nn (t):0≤f t:=mul_nonneg (by dsimp [l];positivity) (bound p a pos t).1
  have dom (t:ℕ):f t≤major t:=by
    have a0:0≤(t:ℝ):=Nat.cast_nonneg _
    have x0:0≤l:=by linarith
    have first:(l+t)^d≤(2*l)^d*((t:ℝ)^d+1):=by
      by_cases h:(t:ℝ)≤1
      · have lt:l+t≤2*l:=by linarith
        have a1:=pow_le_pow_left₀ (by positivity:0≤l+t) lt d
        exact a1.trans (le_mul_of_one_le_right (pow_nonneg (mul_nonneg (by norm_num) x0) _) (by linarith [pow_nonneg a0 d]))
      · have tt:1≤(t:ℝ):=by linarith
        have lt:l+t≤(2*l)*t:=by nlinarith [mul_nonneg (sub_nonneg.mpr lpos) (sub_nonneg.mpr tt)]
        have a1:=pow_le_pow_left₀ (by positivity:0≤l+t) lt d
        rw [mul_pow] at a1
        exact a1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have ord:=mul_le_mul first (bound p a pos t).2 (bound p a pos t).1 (by positivity)
    simpa only [f,major,g,base,mul_pow,add_mul,one_mul,mul_assoc] using ord
  have cost:Summable f:=Summable.of_nonneg_of_le nn dom big
  refine ⟨cost,(cost.tsum_le_tsum dom big).trans_eq ?_⟩
  rw [show major=(fun t=>(2^d*l^d)*(g t+base t)) from rfl,tsum_mul_left];unfold c;ring
#print axioms reads
#print axioms charged
end Paper7.QuantumSamplingCost
end
