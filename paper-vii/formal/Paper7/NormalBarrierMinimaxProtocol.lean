import Paper7.NormalBarrierMinimax
import Paper7.NormalBarrierAdaptive
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Exact minimax and adaptive zero-input expected price, with both
strategy distributions realized by the explicit rank-one tensor probes
and hard tables. Independent repetition samples whole length-w seeds. -/

namespace Paper7.NormalBarrier.Minimax
open scoped BigOperators

variable {Ω:Type*} [Fintype Ω]

noncomputable def fraction {w:ℕ} (A:Table w) := (detection A:ℝ)/(3:ℝ)^w

noncomputable def chance {w:ℕ} (μ:Ω→ℝ) (g:Ω→Probe w) (A:Table w) := ∑ω,μ ω*(weight (observe (g ω) A):ℝ)

theorem uniform_guarantee {w:ℕ} (A:Table w) (some:∃x,A x≠0) : (2/3:ℝ)^w≤fraction A := by
  rw [fraction,div_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast two_directions w A some) (by positivity)

theorem minimax_upper {w:ℕ} (μ:Ω→ℝ) (positive:∀ω,0≤μ ω) (normalized:∑ω,μ ω=1) (g:Ω→Probe w) :
    ∃a:Seed w,chance μ g (rankOne a)≤(2/3:ℝ)^w := by
  have each (ω) : (∑a:Seed w,(weight (observe (g ω) (rankOne a)):ℝ))≤(2:ℝ)^w := by
    exact_mod_cast adversarial_cap (g ω)
  have total : (∑a:Seed w,chance μ g (rankOne a))≤(2:ℝ)^w := by
    unfold chance; rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
    apply (Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (each ω) (positive ω))).trans_eq
    rw [←Finset.sum_mul,normalized,one_mul]
  by_contra! all
  have large := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ:Finset (Seed w))) Finset.univ_nonempty (fun a _ => all a)
  have size : Fintype.card (Seed w)=3^w := by simp [Seed]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,size,Nat.cast_pow,Nat.cast_ofNat,div_pow] at large
  rw [show (3:ℝ)^w*((2:ℝ)^w/3^w)=(2:ℝ)^w by field_simp] at large
  exact (not_lt_of_ge total) large

theorem adaptive_lower {w:ℕ} (μ:Ω→ℝ) (positive:∀ω,0≤μ ω) (P:Ω→Adaptive.Algorithm (Probe w) (ZMod 2)) (ε:ℝ)
    (zero:Adaptive.probability μ observe (0:Table w) P≤ε)
    (yes:∀A:Table w,(∃x,A x≠0)→1-ε≤Adaptive.probability μ observe A P) :
    (1-2*ε)*(3/2:ℝ)^w≤Adaptive.expected μ observe (0:Table w) P := by
  have z (q:Probe w) : observe q (0:Table w)=0 := by simp [observe]
  have read (q:Probe w) (a:Seed w) : Adaptive.detect observe (0:Table w) (rankOne a) q=(weight (observe q (rankOne a)):ℝ) := by
    by_cases e:observe q (rankOne a)=0 <;> simp [Adaptive.detect,weight,z,e]
  have unit (q:Probe w) : (∑a:Seed w,Adaptive.detect observe (0:Table w) (rankOne a) q)≤(2:ℝ)^w := by
    simp only [read]
    exact_mod_cast adversarial_cap q
  have lower := Adaptive.expected_lower observe (0:Table w) rankOne ((2:ℝ)^w) ε unit μ positive P zero
    (fun a => yes _ (rankOne_nonzero a))
  simp only [Seed,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at lower
  rw [div_pow,mul_div_assoc',div_le_iff₀ (by positivity)]
  linarith only [lower]

noncomputable def misses {w:ℕ} (A:Table w) := Finset.univ.filter (fun a:Seed w => observe (uniformProbe a) A=0)

theorem repeat_guarantee {w:ℕ} (A:Table w) (some:∃x,A x≠0) (m:ℕ) :
    ((Fintype.piFinset (fun _:Fin m => misses A)).card:ℝ)/((3:ℝ)^w)^m≤Real.exp (-(m:ℝ)*(2/3:ℝ)^w) := by
  let M := (misses A).card
  have balance : M+detection A=3^w := by
    have hh := Finset.sum_filter_add_sum_filter_not (Finset.univ:Finset (Seed w)) (fun a => observe (uniformProbe a) A=0) (fun _ => (1:ℕ))
    have det : detection A=(Finset.univ.filter (fun a:Seed w => observe (uniformProbe a) A≠0)).card := by
      rw [detection]; simp only [weight,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    rw [det]
    simpa only [M,misses,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Seed,Fintype.card_fun,Fintype.card_fin] using hh
  have ds := two_directions w A some
  have tally : (M:ℝ)+(2:ℝ)^w≤(3:ℝ)^w := by exact_mod_cast (Nat.add_le_add_left ds M).trans balance.le
  have one : (M:ℝ)/(3:ℝ)^w≤1-(2/3:ℝ)^w := by rw [div_pow,le_sub_iff_add_le,←add_div,div_le_one (by positivity)]; exact tally
  have small : (M:ℝ)/(3:ℝ)^w≤Real.exp (-(2/3:ℝ)^w) := by linarith only [one,Real.add_one_le_exp (-(2/3:ℝ)^w)]
  simp only [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_pow,←div_pow]
  apply (pow_le_pow_left₀ (by positivity) small m).trans_eq
  rw [←Real.exp_nat_mul]
  congr 1; ring

end Paper7.NormalBarrier.Minimax

#print axioms Paper7.NormalBarrier.Minimax.minimax_upper
#print axioms Paper7.NormalBarrier.Minimax.adaptive_lower
#print axioms Paper7.NormalBarrier.Minimax.repeat_guarantee
