import Paper7.CircuitOraclePlan
import Paper7.CircuitOracleAsymptotic

/-! The hidden-table lemma in the original per-input formulation.
A row's adaptive program may read any other row. The same advice
is supplied to all rows, and the table is fixed before that advice. -/

namespace Paper7.CircuitLanguages.Hidden
open Filter Asymptotics ReductionCalls

def rowExperiment {S : Type} (p : Flags B→Fin N→Plan S (Cell N A) Bool Bool) :
    Experiment (Tree (Cell N A) (Flags N)) N A B where
  run := Tree.routine (fun _ => false)
  start s := Tree.gather N (fun i => Tree.ofPlan (p s i))

theorem rows_exact {S : Type} (p : Flags B→Fin N→Plan S (Cell N A) Bool Bool)
    (u : World N A) (b : Flags B) (T : ℕ)
    (budget : ∀i,(queries (mark u) (p b i)).length≤T) :
    (rowExperiment p).run.output ((rowExperiment p).run.raw ((rowExperiment p).start b) (mark u) (N*T))=
      fun i => result (mark u) (p b i) := by
  have ⟨out,trace⟩ := Tree.gather_exact (mark u) N (fun i => Tree.ofPlan (p b i)) T (fun i => by
    rw [(Tree.ofPlan_exact ..).2]
    exact budget i)
  dsimp only [rowExperiment]
  rw [Tree.raw_value _ _ _ _ trace]
  funext i
  exact (out i).trans (Tree.ofPlan_exact ..).1

theorem per_row (w B T : ℕ→ℕ) (wide : Tendsto w atTop atTop)
    (rowScale : (fun n => (w n:ℝ)) =o[atTop] (fun n => ((2^n:ℕ):ℝ)))
    (adviceScale : (fun n => (B n:ℝ)) =o[atTop] (fun n => ((2^n:ℕ):ℝ)))
    (probe : ∀ᶠ n in atTop,0<T n ∧ Real.logb 2 (T n)≤(w n:ℝ)/4) :
    ∀ᶠ n in atTop,∀(S : Type) (p : Flags (B n)→Fin (2^n)→Plan S (Cell (2^n) (2^(w n))) Bool Bool),
      (∀u b i,(queries (mark u) (p b i)).length≤T n) →
      ∃u:World (2^n) (2^(w n)),∀b,∃i,result (mark u) (p b i)≠u.1 i := by
  filter_upwards [eventual_failure w B T wide rowScale adviceScale probe] with n failure
  intro S p budget
  obtain ⟨u,bad⟩ := failure _ (rowExperiment p)
  refine ⟨u,fun b => ?_⟩
  by_contra! all
  apply bad b
  rw [rows_exact p u b _ (budget u b)]
  exact funext all

end Paper7.CircuitLanguages.Hidden
#print axioms Paper7.CircuitLanguages.Hidden.per_row
