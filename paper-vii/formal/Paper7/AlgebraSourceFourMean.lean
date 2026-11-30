import Paper7.AlgebraSourceFourChoices

/-! The source's balanced arc cut has positive crossing density in the
actual original random four-switch. The independent-arc comparison and
the exact one-third mixed-colour calculation are both charged here. -/
namespace Paper7.SourceFourMean
open Finset MainAverage DrawLaw TourSampling SourceFourChoices PairBias
open scoped Classical BigOperators

variable {X : Type} [Fintype X] [Nonempty X]

def opposite (C : X → Bool) (p : X × X) : ℚ := indicator (C p.1 ≠ C p.2)

omit [Fintype X] [Nonempty X] in
theorem opposite_formula (C : X → Bool) (p : X × X) :
    opposite C p = bit C p.1 + bit C p.2 - 2 * (bit C p.1 * bit C p.2) := by
  cases a : C p.1 <;> cases b : C p.2 <;> norm_num [opposite,indicator,bit,a,b]

theorem independent (C : X → Bool) :
    mean (opposite C) = 2 * mean (bit C) * (1-mean (bit C)) := by
  change mean (fun p : X × X => opposite C p) = _
  simp_rw [opposite_formula]
  rw [mean_sub,mean_add,marginalL,marginalR,AnalysisSplit.mean_scale,PairBias.independent]
  ring

omit [Fintype X] [Nonempty X] in
theorem bounded (C : X → Bool) (p : X × X) : |opposite C p| ≤ 1 := by
  unfold opposite indicator; split <;> norm_num

theorem independent_lower (C : X → Bool)
    (red : (1:ℚ)/20 ≤ mean (bit C)) (blue : mean (bit C) ≤ (19:ℚ)/20) :
    (19:ℚ)/200 ≤ mean (opposite C) := by
  rw [independent]
  have h := mul_nonneg (sub_nonneg.mpr red) (sub_nonneg.mpr blue)
  nlinarith only [h]

theorem actual_lower {N : ℕ} (large : 320 ≤ N) (C : Arrow (Fin N) → Bool)
    (red : (1:ℚ)/20 ≤ mean (bit C)) (blue : mean (bit C) ≤ (19:ℚ)/20) :
    (1:ℚ)/50 ≤ mean (chance C) := by
  have four : 4 ≤ N := by omega
  letI : Nonempty (Arrow (Fin N)) := Fintype.card_pos_iff.mp (by
    simp only [Fintype.card_embedding_eq,Fintype.card_bool,Fintype.card_fin]
    exact Nat.descFactorial_pos.mpr (by omega))
  letI : Nonempty (End4 ↪ Fin N) := Fintype.card_pos_iff.mp (by
    simp only [Fintype.card_embedding_eq,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    exact Nat.descFactorial_pos.mpr four)
  have compare := DrawLaw.two (by omega : 8≤N) (opposite C) (bounded C)
  have drift := (abs_le.mp compare).1
  have mix := mean_mono (opposite_min C)
  rw [mean_div] at mix
  have lower := independent_lower C red blue
  have np : (0:ℚ) < N := by exact_mod_cast (show 0<N by omega)
  have big : (320:ℚ) ≤ N := by exact_mod_cast large
  have error : (8:ℚ)/N ≤ 1/40 := (div_le_iff₀ np).mpr (by linarith only [big])
  change mean (fun p : End4 ↪ Fin N => opposite C (split p))/3 ≤ mean (chance C) at mix
  linarith only [drift,mix,lower,error]

#print axioms independent
#print axioms independent_lower
#print axioms actual_lower
end Paper7.SourceFourMean
