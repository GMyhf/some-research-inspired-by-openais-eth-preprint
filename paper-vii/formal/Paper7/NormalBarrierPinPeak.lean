import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Peak dominance for every partial Boolean pin. Parameterizing by
its set of free coordinates, every smaller extension drops a unique
subset from the all-ones extension. -/

noncomputable section
namespace Paper7.NormalBarrier.Peak
open scoped BigOperators
variable {V:Type*} [DecidableEq V]

theorem tail_mass (T:Finset V) (w:ℕ) (size:T.card≤w) (B:ℝ) (pos:0<B) (large:(w:ℝ)≤B) :
    ∑W∈T.powerset.erase ∅,(1/B)^W.card≤2*(w:ℝ)/B := by
  have all : (∑W∈T.powerset,(1/B)^W.card)=(1+1/B)^T.card := by
    simpa using (Finset.prod_one_add (s := T) (f := fun _ => 1/B)).symm
  have decomp := Finset.sum_erase_add (f := fun W:Finset V => (1/B)^W.card) _ (Finset.empty_mem_powerset T)
  rw [all] at decomp
  simp only [Finset.card_empty,pow_zero] at decomp
  let a := (w:ℝ)/B
  have ap : 0≤a := by dsimp [a]; positivity
  have asmall : a≤1 := (div_le_one pos).mpr large
  have one : 1+1/B≤Real.exp (1/B) := by linarith [Real.add_one_le_exp (1/B)]
  have pow := pow_le_pow_left₀ (by positivity : 0≤1+1/B) one T.card
  rw [←Real.exp_nat_mul] at pow
  have order : (T.card:ℝ)*(1/B)≤a := by
    dsimp [a]; rw [mul_one_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast size) pos.le
  have up := pow.trans (Real.exp_le_exp.mpr order)
  have ex := Real.abs_exp_sub_one_le (by simpa [abs_of_nonneg ap] using asmall : |a|≤1)
  rw [abs_of_nonneg ap] at ex
  have exp := (le_abs_self (Real.exp a-1)).trans ex
  dsimp [a] at exp up; rw [mul_div_assoc]; linarith

theorem shrink (A W:Finset V) (sub:W⊆A) (B:ℝ) (pos:0<B) :
    B^(A\W).card=B^A.card*(1/B)^W.card := by
  rw [Finset.card_sdiff_of_subset sub,pow_sub₀ B (ne_of_gt pos) (Finset.card_le_card sub),one_div,inv_pow]

def pinned (A T:Finset V) (B:ℝ) (score:Finset V→ℝ) :=
  ∑W∈T.powerset,B^(A\W).card*score (A\W)

theorem pin_sign (A T:Finset V) (free:T⊆A) (w:ℕ) (size:T.card≤w) (B c:ℝ) (pos:0<B)
    (large:(w:ℝ)≤B) (cpos:0≤c) (tight:c*(2*(w:ℝ)/B)<1) (score:Finset V→ℝ)
    (bound:∀s,|score s|≤c) (gap:1≤|score A|) :
    0<pinned A T B score ↔ 0<score A := by
  let tail := ∑W∈T.powerset.erase ∅,(1/B)^W.card*score (A\W)
  have mass := tail_mass T w size B pos large
  have boundTail : |tail|<1 := by
    calc
      _ ≤ ∑W∈T.powerset.erase ∅,|(1/B)^W.card*score (A\W)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑W∈T.powerset.erase ∅,c*(1/B)^W.card := Finset.sum_le_sum (fun W _ => by
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤(1/B)^W.card),mul_comm c]
        exact mul_le_mul_of_nonneg_left (bound _) (by positivity))
      _ = c*(∑W∈T.powerset.erase ∅,(1/B)^W.card) := (Finset.mul_sum ..).symm
      _ ≤ c*(2*(w:ℝ)/B) := mul_le_mul_of_nonneg_left mass cpos
      _ < 1 := tight
  have eq : pinned A T B score=B^A.card*(score A+tail) := by
    unfold pinned
    calc
      _ = B^A.card * (∑W∈T.powerset,(1/B)^W.card*score (A\W)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro W h
        rw [shrink A W ((Finset.mem_powerset.mp h).trans free) B pos,mul_assoc]
      _ = _ := by
        have split := Finset.sum_erase_add (f := fun W:Finset V => (1/B)^W.card*score (A\W)) _ (Finset.empty_mem_powerset T)
        simp only [Finset.card_empty,pow_zero,one_mul,Finset.sdiff_empty] at split
        rw [←split,add_comm]
  rw [eq,mul_pos_iff_of_pos_left (pow_pos pos _)]
  rcases abs_cases (score A) with h|h <;> rcases abs_lt.mp boundTail with ⟨l,u⟩ <;> rw [h.1] at gap <;> constructor <;> intro v <;> linarith

end Paper7.NormalBarrier.Peak

#print axioms Paper7.NormalBarrier.Peak.pin_sign
