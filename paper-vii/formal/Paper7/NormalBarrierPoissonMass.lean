import Paper7.NormalBarrierBalancedWitnessSampling
import Mathlib.Probability.Distributions.Poisson
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! The original independent-Poisson argument's normalization, mean,
mode and explicit central mass bound. No asymptotic factorial estimate
or replacement sampling distribution is used. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessPoisson

open ProbabilityTheory Finset
open scoped BigOperators NNReal

def mass (r : ℝ≥0) (n : ℕ) : ℝ := poissonPMFReal r n

theorem nonnegative (r : ℝ≥0) (n : ℕ) : 0≤mass r n := poissonPMFReal_nonneg

theorem normalized (r : ℝ≥0) : HasSum (mass r) 1 := poissonPMFRealSum r

theorem recurrence (r : ℝ≥0) (n : ℕ) :
    ((n+1:ℕ):ℝ)*mass r (n+1)=(r:ℝ)*mass r n := by
  unfold mass poissonPMFReal
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  have hn : ((n+1:ℕ):ℝ)≠0 := by positivity
  have hf : (n.factorial:ℝ)≠0 := by positivity
  field_simp

theorem mean (r : ℝ≥0) : HasSum (fun n : ℕ=>(n:ℝ)*mass r n) (r:ℝ) := by
  have shifted : HasSum (fun n : ℕ=>((n+1:ℕ):ℝ)*mass r (n+1)) (r:ℝ) := by
    simpa only [recurrence,mul_one] using (normalized r).mul_left (r:ℝ)
  simpa only [sum_range_one,Nat.cast_zero,zero_mul,add_zero] using
    (hasSum_nat_add_iff (f:=fun n : ℕ=>(n:ℝ)*mass r n) (g:=(r:ℝ)) 1).mp shifted

theorem ascend (t k : ℕ) (small : k+1≤t) : mass t k≤mass t (k+1) := by
  have eq:=recurrence (t:ℝ≥0) k
  have comparison : (((k+1:ℕ):ℝ))*mass t k≤(t:ℝ)*mass t k :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast small) (nonnegative t k)
  have positive : (0:ℝ)<((k+1:ℕ):ℝ) := by positivity
  norm_cast at eq
  nlinarith

theorem descend (t k : ℕ) (large : t≤k+1) : mass t (k+1)≤mass t k := by
  have eq:=recurrence (t:ℝ≥0) k
  have comparison : (t:ℝ)*mass t k≤(((k+1:ℕ):ℝ))*mass t k :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast large) (nonnegative t k)
  have positive : (0:ℝ)<((k+1:ℕ):ℝ) := by positivity
  norm_cast at eq
  nlinarith

theorem mode (t k : ℕ) : mass t k≤mass t t := by
  by_cases small : k≤t
  · have grow : ∀j,k≤j → j≤t → mass t k≤mass t j := by
      intro j hj
      induction j,hj using Nat.le_induction with
      | base=>intro _;exact le_rfl
      | succ j hj ih=>intro bound;exact (ih (by omega)).trans (ascend t j bound)
    exact grow t small le_rfl
  · have large : t≤k := by omega
    clear small
    induction k,large using Nat.le_induction with
    | base=>exact le_rfl
    | succ k hk ih=>exact (descend t k (by omega)).trans ih

theorem half_prefix (t : ℕ) : (1/2:ℝ)≤∑n∈range (2*t+1),mass t n := by
  let N:=2*t+1
  let f : ℕ→ℝ := fun n=>if n∈range N then (N:ℝ)*mass t n else 0
  have finite : HasSum f ((N:ℝ)*∑n∈range N,mass t n) := by
    have h : HasSum f (∑n∈range N,f n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn=>by simp only [f,if_neg hn])
    simpa only [f,Finset.sum_ite_mem,Finset.inter_self,Finset.mul_sum] using h
  have comparison (n : ℕ) : (N:ℝ)*mass t n≤(n:ℝ)*mass t n+f n := by
    by_cases inside : n∈range N
    · simp only [f,if_pos inside]
      have h : 0≤(n:ℝ)*mass t n := mul_nonneg (Nat.cast_nonneg _) (nonnegative _ _)
      linarith
    · have le : N≤n := by simpa only [mem_range,not_lt] using inside
      simpa only [f,if_neg inside,add_zero] using
        mul_le_mul_of_nonneg_right (show (N:ℝ)≤n by exact_mod_cast le) (nonnegative _ _)
  have total := hasSum_le comparison ((normalized t).mul_left (N:ℝ)) ((mean t).add finite)
  have positive : (0:ℝ)<(N:ℝ) := by dsimp [N];positivity
  have cast : (N:ℝ)=2*(t:ℝ)+1 := by dsimp [N];push_cast;ring
  simp only [mul_one,NNReal.coe_natCast] at total
  rw [cast] at total
  have nonnegative_sum : 0≤∑n∈range N,mass t n := sum_nonneg (fun n _=>nonnegative _ _)
  change (1/2:ℝ)≤∑n∈range N,mass t n
  nlinarith

theorem center_lower (t : ℕ) : (1:ℝ)/(4*t+2)≤mass t t := by
  have lower:=half_prefix t
  have upper : (∑n∈range (2*t+1),mass t n)≤(2*(t:ℝ)+1)*mass t t := by
    calc
      _ ≤∑_n∈range (2*t+1),mass t t := sum_le_sum (fun n _=>mode t n)
      _ =_ := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<4*t+2)).mpr
  nlinarith

#print axioms mean
#print axioms mode
#print axioms center_lower

end Paper7.NormalBarrier.WitnessPoisson
end
