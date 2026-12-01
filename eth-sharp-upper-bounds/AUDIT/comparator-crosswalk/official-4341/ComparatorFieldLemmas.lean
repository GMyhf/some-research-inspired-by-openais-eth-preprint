import SmallOfficialInterface
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

namespace ComparatorFieldLemmas

theorem inner_sorted_nodup {n : Nat} (C : SAT.Clause (Fin n)) :
    (Encoding.clauseNumbers C).Pairwise (· ≤ ·) ∧
    (Encoding.clauseNumbers C).Nodup :=
  ⟨Finset.pairwise_sort _ _, Finset.sort_nodup _ _⟩

theorem outer_sorted_nodup {n : Nat} (F : SAT.CNF (Fin n)) :
    (Encoding.cnfNumbers F).Pairwise (· ≤ ·) ∧
    (Encoding.cnfNumbers F).Nodup :=
  ⟨Finset.pairwise_sort _ _, Finset.sort_nodup _ _⟩

theorem monitor_config {M : PrimitiveMachine} (c : LocatedCfg M) (z : M.Cfg) :
    (c.monitor z).config = z := by
  cases h : c.config.state with
  | inl ans => simp [LocatedCfg.monitor, h]
  | inr q =>
    cases ht : M.transition q (c.config.tapes (M.scan q)).head <;>
      simp [LocatedCfg.monitor, h, ht]

theorem located_step_projection (M : PrimitiveMachine) (c : LocatedCfg M) :
    (locatedStep M c).map (fun v => v.config) = M.step c.config := by
  unfold locatedStep
  cases h : M.step c.config with
  | none => rfl
  | some z => simp [monitor_config]

theorem same_length_project (M : PrimitiveMachine) {t : Nat} {u v : LocatedCfg M}
    (h : Trace (locatedStep M) t u v) : Trace M.step t u.config v.config := by
  induction h with
  | refl a => exact .refl _
  | @cons n a b c hab _ ih =>
    apply Trace.cons _ ih
    rw [← located_step_projection M a, hab]
    rfl

theorem same_length_lift (M : PrimitiveMachine) {t : Nat} {u v : M.Cfg}
    (h : Trace M.step t u v) :
    ∀ c : LocatedCfg M, c.config = u →
      ∃ d, Trace (locatedStep M) t c d ∧ d.config = v := by
  induction h with
  | refl a =>
    intro c hc
    exact ⟨c, .refl _, hc⟩
  | @cons n a b z hab _ ih =>
    intro c hc
    have hs : locatedStep M c = some (c.monitor b) := by
      simp [locatedStep, hc, hab]
    obtain ⟨d, hd, he⟩ := ih _ (monitor_config c b)
    exact ⟨d, .cons hs hd, he⟩

theorem initial_visited_exact (M : PrimitiveMachine) (input : List Bool) :
    visitedSpace (locatedInit M input) = input.length - 1 + M.tapeCount := by
  unfold visitedSpace
  calc
    _ = ∑ i : Fin M.tapeCount, ((if i = M.inputTape then input.length - 1 else 0) + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = M.inputTape <;> simp [locatedInit, h]
    _ = _ := by
      rw [Finset.sum_add_distrib,
        Finset.sum_eq_single_of_mem M.inputTape (Finset.mem_univ _)
          (fun j _ hj => by simp [hj])]
      simp

end ComparatorFieldLemmas
#print axioms ComparatorFieldLemmas.inner_sorted_nodup
#print axioms ComparatorFieldLemmas.outer_sorted_nodup
#print axioms ComparatorFieldLemmas.monitor_config
#print axioms ComparatorFieldLemmas.located_step_projection
#print axioms ComparatorFieldLemmas.same_length_project
#print axioms ComparatorFieldLemmas.same_length_lift
#print axioms ComparatorFieldLemmas.initial_visited_exact
