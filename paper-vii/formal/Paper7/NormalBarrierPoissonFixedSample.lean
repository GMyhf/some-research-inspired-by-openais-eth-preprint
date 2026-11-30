import Paper7.NormalBarrierPoissonBuckets
import Paper7.NormalBarrierUniformHistograms

/-! The source's exact fixed-sample failure formula, after conditioning
the normalized independent marked-Poisson experiment on its total. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessPoisson

open Finset
open scoped BigOperators NNReal Classical

variable {J S : Type} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

def noGood (n : ℕ) (positive : 1≤n) (G : J→Finset S) (m : (J×S)→Fin (n+1)) : Prop :=
  ∀j,¬markedGood n positive (G j) (fun y=>m (j,y))

theorem independent_failure (n : ℕ) (positive : 1≤n) (G : J→Finset S) :
    Records.mass (fun m : (J×S)→Fin (n+1)=>joint (suffixRate S) (fun z=>(m z).val))
      (noGood n positive G)=
      ∏j,Records.mass (fun m : S→Fin (n+1)=>joint (suffixRate S) (fun z=>(m z).val))
        (fun m=>¬markedGood n positive (G j) m) := by
  let e : ((J×S)→Fin (n+1))≃(J→S→Fin (n+1)) := Equiv.curry J S (Fin (n+1))
  calc
    _ =∑m : J→S→Fin (n+1),∏j,joint (suffixRate S) (fun z=>(m j z).val)*
        Records.ind (¬markedGood n positive (G j) (m j)) := by
      rw [←e.sum_comp]
      unfold Records.mass
      apply sum_congr rfl
      intro m _
      simp only [noGood,Records.ind_forall,joint,Fintype.prod_prod_type,prod_mul_distrib]
      rfl
    _ =_ := by unfold Records.mass;rw [Fintype.prod_sum]

theorem independent_failure_bound [Nonempty S] (n : ℕ) (positive : 1≤n) (G : J→Finset S)
    (half : ∀j,Fintype.card S≤2*(G j).card) :
    Records.mass (fun m : (J×S)→Fin (n+1)=>joint (suffixRate S) (fun z=>(m z).val))
      (noGood n positive G)≤(1-Real.exp (-1)/2)^Fintype.card J := by
  rw [independent_failure]
  calc
    _ ≤∏_j : J,(1-Real.exp (-1)/2) := by
      apply prod_le_prod
      · intro j _
        unfold Records.mass
        apply sum_nonneg
        intro m _
        exact mul_nonneg (joint_nonnegative (suffixRate S) (fun z=>(m z).val)) (Records.ind_nonneg _)
      · intro j _
        exact marked_failure_half n positive (G j) (half j)
    _ =_ := by rw [prod_const,card_univ]

theorem fixed_sample_failure [Nonempty J] [Nonempty S] (n : ℕ) (positive : 1≤n)
    (buckets : Fintype.card J=n) (G : J→Finset S) (half : ∀j,Fintype.card S≤2*(G j).card) :
    uniformMean n (fun m : (J×S)→Fin (n+1)=>Records.ind (noGood n positive G m))≤
      (4*(n:ℝ)+2)*(1-1/(2*Real.exp 1))^n := by
  let F : ((J×S)→Fin (n+1))→ℝ := fun m=>Records.ind (noGood n positive G m)
  have rate : (Fintype.card (J×S):ℝ≥0)*suffixRate S=(n:ℝ≥0) := by
    rw [Fintype.card_prod,Nat.cast_mul,mul_assoc,suffix_rate,mul_one,buckets]
  have conditioned:=conditional_event_le (J:=J×S) (suffixRate S) n F (fun m=>Records.ind_nonneg _)
  rw [rate] at conditioned
  change mass (n:ℝ≥0) n*uniformMean n F≤
    Records.mass (fun m : (J×S)→Fin (n+1)=>joint (suffixRate S) (fun z=>(m z).val)) (noGood n positive G) at conditioned
  have bound:=(conditioned.trans (independent_failure_bound n positive G half))
  rw [buckets] at bound
  have nonnegativeF : 0≤uniformMean n F :=
    div_nonneg (sum_nonneg (fun _ _=>Records.ind_nonneg _)) (by positivity)
  have center : 1≤(4*(n:ℝ)+2)*mass (n:ℝ≥0) n := by
    have h:=(div_le_iff₀ (by positivity : (0:ℝ)<4*(n:ℝ)+2)).mp (center_lower n)
    nlinarith
  have expression : 1-Real.exp (-1)/2=1-1/(2*Real.exp 1) := by
    rw [Real.exp_neg]
    field_simp
  change uniformMean n F≤_
  calc
    _ ≤((4*(n:ℝ)+2)*mass (n:ℝ≥0) n)*uniformMean n F := by nlinarith
    _ =(4*(n:ℝ)+2)*(mass (n:ℝ≥0) n*uniformMean n F) := by ring
    _ ≤(4*(n:ℝ)+2)*(1-Real.exp (-1)/2)^n := mul_le_mul_of_nonneg_left bound (by positivity)
    _ =_ := by rw [expression]

#print axioms independent_failure
#print axioms fixed_sample_failure

end Paper7.NormalBarrier.WitnessPoisson
end
