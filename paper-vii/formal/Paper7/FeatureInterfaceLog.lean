import Paper7.FeatureInterfaceLower
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Paper7.FeatureInterface

open SharedCircuit TreeDescent MvPolynomial

variable {B I K : Type} [Field K] [DecidableEq B] [Fintype B]

def LowerReal (P : MvPolynomial I K) (b : ℝ) : Prop :=
  ∀ c : Circuit K I Unit, c.evalMap C X () = P → b ≤ c.gates

theorem real_substitution_bound {d n : ℕ} {b k : ℝ}
    (p : Program (FeatureProgram.Gate B K d) n) (o : Fin n) (j : Fin d)
    (c : (B → Bool) → K) (correct : ∀ x, FeatureProgram.values p x o j = c x)
    (producer : Circuit K I (B×Bool)) (paid : (producer.gates : ℝ) ≤ k)
    (hard : LowerReal (substitution producer (weightedPolynomial c)) b) :
    b ≤ (bound n (Fintype.card B) d (FeatureContexts.width (FeatureProgram.erase p)) : ℝ)+k := by
  have hl := hard (.seq producer (FeatureCompiler.weighted p o j)) (by
    rw [composition,original_polynomial p o j c correct])
  have hc : ((FeatureCompiler.weighted p o j).gates : ℝ) ≤
      bound n (Fintype.card B) d (FeatureContexts.width (FeatureProgram.erase p)) := by
    exact_mod_cast FeatureCompiler.weighted_cost p o j
  simp only [Circuit.gates,Nat.cast_add] at hl
  linarith

theorem real_projection_bound {d n : ℕ} {b : ℝ}
    (p : Program (FeatureProgram.Gate B K d) n) (o : Fin n) (j : Fin d)
    (c : (B → Bool) → K) (correct : ∀ x, FeatureProgram.values p x o j = c x)
    (pin : B×Bool → Wire K I)
    (hard : LowerReal (ArithmeticProjection.project pin (weightedPolynomial c)) b) :
    b ≤ (bound n (Fintype.card B) d (FeatureContexts.width (FeatureProgram.erase p)) : ℝ) := by
  have hl := hard (ArithmeticProjection.circuit pin (FeatureCompiler.weighted p o j)) (by
    rw [ArithmeticProjection.correct,original_polynomial p o j c correct])
  rw [ArithmeticProjection.cost] at hl
  exact hl.trans (by exact_mod_cast FeatureCompiler.weighted_cost p o j)

theorem log_bound (s r d w : ℕ) :
    Real.logb 2 (bound s r d w : ℝ) =
      4+Real.logb 2 (s+1)+Real.logb 2 (r+1)+3*Real.logb 2 (d+1)+w := by
  have h16 : Real.logb 2 16 = 4 := by
    rw [show (16 : ℝ) = 2^4 from by norm_num,Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  simp only [bound,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),h16,
    Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

theorem logarithmic (s r d w : ℕ) {b k : ℝ} (positive : 0 < b-k)
    (cost : b ≤ (bound s r d w : ℝ)+k) :
    Real.logb 2 (s+1)+w+3*Real.logb 2 (d+1) ≥
      Real.logb 2 (b-k)-Real.logb 2 (r+1)-4 := by
  have sub : b-k ≤ (bound s r d w : ℝ) := by linarith
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) positive sub
  rw [log_bound] at hl
  linarith

theorem logarithmic_substitution {d n : ℕ} {b k : ℝ}
    (p : Program (FeatureProgram.Gate B K d) n) (o : Fin n) (j : Fin d)
    (c : (B → Bool) → K) (correct : ∀ x, FeatureProgram.values p x o j = c x)
    (producer : Circuit K I (B×Bool)) (paid : (producer.gates : ℝ) ≤ k)
    (hard : LowerReal (substitution producer (weightedPolynomial c)) b) (positive : 0 < b-k) :
    Real.logb 2 (n+1)+FeatureContexts.width (FeatureProgram.erase p)+3*Real.logb 2 (d+1) ≥
      Real.logb 2 (b-k)-Real.logb 2 (Fintype.card B+1)-4 :=
  logarithmic _ _ _ _ positive (real_substitution_bound p o j c correct producer paid hard)

theorem logarithmic_projection {d n : ℕ} {b : ℝ}
    (p : Program (FeatureProgram.Gate B K d) n) (o : Fin n) (j : Fin d)
    (c : (B → Bool) → K) (correct : ∀ x, FeatureProgram.values p x o j = c x)
    (pin : B×Bool → Wire K I)
    (hard : LowerReal (ArithmeticProjection.project pin (weightedPolynomial c)) b) (positive : 0 < b) :
    Real.logb 2 (n+1)+FeatureContexts.width (FeatureProgram.erase p)+3*Real.logb 2 (d+1) ≥
      Real.logb 2 b-Real.logb 2 (Fintype.card B+1)-4 := by
  have h := logarithmic n (Fintype.card B) d (FeatureContexts.width (FeatureProgram.erase p))
    (k:=0) (by simpa using positive) (by simpa using real_projection_bound p o j c correct pin hard)
  simpa using h

end Paper7.FeatureInterface

#print axioms Paper7.FeatureInterface.logarithmic_substitution
#print axioms Paper7.FeatureInterface.logarithmic_projection
