import Paper7.CNFCloningWeights

/-! A marked unary factor occupies its own original root copy. That root
has no old-clause incidence and only two equality-cycle occurrences. -/

namespace Paper7.CNFCloning

open DefinitionalCNF
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem copy_ne_root (F : CNF V) (p : Position F) (v : V) : copy F p≠root F v := by
  intro h
  have hh := congrArg (decode F) h
  rw [decode_copy,decode_root] at hh
  exact Sum.noConfusion hh

omit [Fintype V] in
theorem source_root_occurrences (F : CNF V) (v : V) : occurrences (source F) (root F v)=0 := by
  unfold occurrences
  rw [List.countP_eq_zero]
  intro l hl
  obtain ⟨c,hc,hl⟩ := List.mem_flatten.mp hl
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
  simpa only [decide_eq_true_eq] using copy_ne_root F ⟨i,j⟩ v

theorem marked_root_occurrences (F : CNF V) (v : V) : occurrences (encode F) (root F v)+1=3 := by
  rw [encode,occurrences_append,source_root_occurrences,cycle_occurrences]

noncomputable def markUse (F : CNF V) (marked : Finset V) (c : Clone F) : ℕ :=
  if ∃ v∈marked, root F v=c then 1 else 0

theorem total_occurrence_three (F : CNF V) (marked : Finset V) (c : Clone F) :
    occurrences (encode F) c+markUse F marked c≤3 := by
  unfold markUse
  split_ifs with h
  · obtain ⟨v,_,rfl⟩ := h
    exact (marked_root_occurrences F v).le
  · simpa using occurrence_three F c

omit [Fintype V] [DecidableEq V] in
theorem root_unique (F : CNF V) (v w : V) : root F v=root F w ↔ v=w := by
  constructor
  · exact fun h => congrArg Sigma.fst h
  · rintro rfl; rfl

#print axioms source_root_occurrences
#print axioms marked_root_occurrences
#print axioms total_occurrence_three
#print axioms root_unique

end Paper7.CNFCloning
