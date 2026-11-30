import Paper7.NormalBarrierRecordMatching
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Finite independent thinning of the full Boolean cube. A selected point
is encoded by a false coin (probability p in the existing Records law).
For each permitted relabeling, independent bucket failures multiply. This
gives a single, sparse witness list simultaneously for whole families of
coordinate changes and varying per-bucket good suffixes. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessSampling

open Records
open scoped BigOperators Classical

variable {I J S T : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype S] [DecidableEq S] [Fintype T]

def single (i : S) (j : S) := decide (j ≠ i)

omit [Fintype S] in
theorem single_injective : Function.Injective (single (S := S)) := by
  intro i j eq
  by_contra ne
  have atI := congrFun eq i
  simp [single,ne] at atI

def isolated (G : Finset S) (x : S → Bool) := ∃ i ∈ G, x = single i

theorem single_weight (p : ℝ) (i : S) :
    mu p (single i) = p*(1-p)^(Fintype.card S-1) := by
  unfold mu
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have rest : (∏ j ∈ (Finset.univ.erase i), coin p (single i j)) =
      (1-p)^(Fintype.card S-1) := by
    calc
      _ = ∏ _j ∈ (Finset.univ.erase i), (1-p) := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [coin,single,Finset.ne_of_mem_erase hj]
      _ = _ := by simp
  rw [rest]
  simp [coin,single,mul_comm]

theorem isolated_mass (p : ℝ) (G : Finset S) :
    mass (mu p) (isolated G) = G.card*(p*(1-p)^(Fintype.card S-1)) := by
  unfold mass
  have on : (∑x : S→Bool,mu p x*ind (isolated G x)) =
      ∑x ∈ (Finset.univ.filter (isolated G)), mu p x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : isolated G x <;> simp [ind,h]
  rw [on]
  have eq : (Finset.univ.filter (isolated G)) = G.image single := by
    ext x; simp [isolated,eq_comm]
  rw [eq,Finset.sum_image (fun _ _ _ _ e => single_injective e)]
  simp only [single_weight,Finset.sum_const,nsmul_eq_mul]

theorem not_mass {X : Type*} [Fintype X] [DecidableEq X] (p : ℝ) (P : (X→Bool)→Prop) :
    mass (mu p) (fun x => ¬P x) = 1 - mass (mu p) P := by
  have eq : mass (mu p) (fun x => ¬P x) + mass (mu p) P = 1 := by
    unfold mass
    rw [←Finset.sum_add_distrib,←prob_all X p]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : P x <;> simp [ind,hx]
  linarith

def split (e : I ≃ J×S) : (I→Bool) ≃ (J→S→Bool) :=
  (Equiv.arrowCongr e (Equiv.refl Bool)).trans (Equiv.curry J S Bool)

omit [DecidableEq I] [DecidableEq J] [DecidableEq S] in
theorem split_weight (e : I ≃ J×S) (p : ℝ) (x : I→Bool) :
    mu p x = ∏ j : J, mu p (split e x j) := by
  unfold mu
  rw [←e.symm.prod_comp (fun i => coin p (x i)),Fintype.prod_prod_type]
  rfl

theorem no_bucket (e : I ≃ J×S) (G : J→Finset S) (p : ℝ) :
    mass (mu p) (fun x => ∀ j, ¬isolated (G j) (split e x j)) =
      ∏ j, (1-(G j).card*(p*(1-p)^(Fintype.card S-1))) := by
  calc
    _ = ∑ z : J→S→Bool, ∏ j, mu p (z j) * ind (¬isolated (G j) (z j)) := by
      rw [←(split e).sum_comp]
      unfold mass
      apply Finset.sum_congr rfl
      intro x _
      rw [split_weight e,ind_forall,Finset.prod_mul_distrib]
    _ = ∏ j, mass (mu p) (fun x => ¬isolated (G j) x) := by unfold mass; rw [Fintype.prod_sum]
    _ = _ := by simp only [not_mass,isolated_mass]

private theorem coin_survival (p : ℝ) (h1 : p≤1) (n : ℕ) :
    1-(n:ℝ)*p ≤ (1-p)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1)
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (sq_nonneg p)]

def chance (S : Type*) [Fintype S] : ℝ := (2*Fintype.card S)⁻¹

private theorem chance_bounds (S : Type*) [Fintype S] [Nonempty S] :
    0 < chance S ∧ chance S ≤ 1 ∧ (Fintype.card S : ℝ)*chance S = 1/2 := by
  have hs : (1:ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  unfold chance
  refine ⟨by positivity,?_,?_⟩
  · rw [inv_le_one₀ (by positivity)]
    linarith
  · field_simp

theorem no_bucket_bound [Nonempty S] (e : I ≃ J×S) (G : J→Finset S) :
    mass (mu (chance S)) (fun x => ∀ j, ¬isolated (G j) (split e x j)) ≤
      Real.exp (-(∑ j,(G j).card : ℝ)/(4*Fintype.card S)) := by
  let p := chance S
  obtain ⟨positive,atMost,rate⟩ := chance_bounds S
  have survive : (1/2 : ℝ) ≤ (1-p)^(Fintype.card S-1) := by
    apply le_trans _ (coin_survival p atMost _)
    have dec : ((Fintype.card S-1:ℕ):ℝ) ≤ Fintype.card S := by exact_mod_cast Nat.sub_le _ _
    have cmp := mul_le_mul_of_nonneg_right dec positive.le
    change (Fintype.card S:ℝ)*p = 1/2 at rate
    linarith
  rw [no_bucket]
  have localBound (j : J) : 1-(G j).card*(p*(1-p)^(Fintype.card S-1)) ≤
      Real.exp (-((G j).card*(p/2))) := by
    apply le_trans _ (Real.one_sub_le_exp_neg _)
    have p1 := mul_le_mul_of_nonneg_left survive positive.le
    have p2 := mul_le_mul_of_nonneg_left p1 (show 0 ≤ ((G j).card:ℝ) by positivity)
    linarith
  calc
    _ ≤ ∏ j, Real.exp (-((G j).card*(p/2))) := by
      apply Finset.prod_le_prod _ (fun j _ => localBound j)
      intro j _
      rw [←isolated_mass,←not_mass]
      exact mass_nonneg (mu_nonneg positive.le atMost) _
    _ = _ := by
      rw [←Real.exp_sum,Finset.sum_neg_distrib,←Finset.sum_mul]
      congr 1
      dsimp [p,chance]
      ring

end Paper7.NormalBarrier.WitnessSampling

#print axioms Paper7.NormalBarrier.WitnessSampling.no_bucket
#print axioms Paper7.NormalBarrier.WitnessSampling.no_bucket_bound
