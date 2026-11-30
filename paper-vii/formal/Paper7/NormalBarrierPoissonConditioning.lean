import Paper7.NormalBarrierPoissonMass
import Paper7.NormalBarrierMultinomialSamples

/-! Independent equal-rate Poisson counts, their actual total-count
law, and the exact conditional multinomial density. Repeated original
uniform draws have precisely this histogram law. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessPoisson

open ProbabilityTheory Finset
open scoped BigOperators NNReal Classical

variable {J : Type} [Fintype J] [DecidableEq J]

def joint (r : ℝ≥0) (m : J→ℕ) : ℝ := ∏j,mass r (m j)

omit [DecidableEq J] in
theorem joint_nonnegative (r : ℝ≥0) (m : J→ℕ) : 0≤joint r m :=
  prod_nonneg (fun j _=>nonnegative r (m j))

omit [DecidableEq J] in
theorem joint_formula (r : ℝ≥0) (m : J→ℕ) :
    joint r m=Real.exp (-(Fintype.card J:ℝ)*r)*(r:ℝ)^(∑j,m j)/(∏j,(m j).factorial:ℝ) := by
  unfold joint mass poissonPMFReal
  rw [prod_div_distrib,prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,←Real.exp_nat_mul]
  simp only [card_univ,mul_neg,mul_comm]

theorem multinomial_total (n : ℕ) :
    (∑m∈piAntidiag (univ : Finset J) n,(Nat.multinomial univ m:ℝ))=(Fintype.card J:ℝ)^n := by
  have h:=Finset.sum_pow_eq_sum_piAntidiag (univ : Finset J) (fun _=>(1:ℝ)) n
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,one_pow,prod_const_one] using h.symm

omit [DecidableEq J] in
theorem conditional_density [Nonempty J] (r : ℝ≥0) (n : ℕ) (m : J→ℕ) (total : ∑j,m j=n) :
    joint r m=mass ((Fintype.card J:ℝ≥0)*r) n*
      ((Nat.multinomial univ m:ℝ)/(Fintype.card J:ℝ)^n) := by
  have factor : (∏j,((m j).factorial:ℝ))*(Nat.multinomial univ m:ℝ)=(n.factorial:ℝ) := by
    have h:=Nat.multinomial_spec univ m
    rw [total] at h
    exact_mod_cast h
  have denom : (∏j,((m j).factorial:ℝ))≠0 := prod_ne_zero_iff.mpr (fun j _=>by positivity)
  have multi : (Nat.multinomial univ m:ℝ)≠0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.multinomial_pos univ m))
  have cards : (Fintype.card J:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [joint_formula,total,mass,poissonPMFReal]
  simp only [NNReal.coe_mul,NNReal.coe_natCast,mul_pow]
  rw [←factor]
  field_simp

theorem total_law [Nonempty J] (r : ℝ≥0) (n : ℕ) :
    (∑m∈piAntidiag (univ : Finset J) n,joint r m)=mass ((Fintype.card J:ℝ≥0)*r) n := by
  calc
    _ =∑m∈piAntidiag (univ : Finset J) n,
        mass ((Fintype.card J:ℝ≥0)*r) n*((Nat.multinomial univ m:ℝ)/(Fintype.card J:ℝ)^n) := by
      apply sum_congr rfl
      intro m hm
      exact conditional_density r n m (mem_piAntidiag.mp hm).1
    _ =_ := by
      rw [←mul_sum,←sum_div,multinomial_total,div_self (by positivity),mul_one]

theorem conditioned_histogram [Nonempty J] (r : ℝ≥0) (positive : 0<r)
    (n : ℕ) (m : J→ℕ) (total : ∑j,m j=n) :
    joint r m/(∑a∈piAntidiag (univ : Finset J) n,joint r a)=
      ((univ.filter (fun x : Fin n→J=>histogram x=index m)).card:ℝ)/(Fintype.card J:ℝ)^n := by
  have massPositive : 0<mass ((Fintype.card J:ℝ≥0)*r) n :=
    poissonPMFReal_pos (mul_pos (by exact_mod_cast Fintype.card_pos) positive)
  rw [total_law,conditional_density r n m total,histogram_count,if_pos total]
  field_simp

#print axioms conditional_density
#print axioms total_law
#print axioms conditioned_histogram

end Paper7.NormalBarrier.WitnessPoisson
end
