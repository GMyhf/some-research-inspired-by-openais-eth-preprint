import Paper7.CircuitLanguageExplicitCounts
import Paper7.ReductionCountingModel

namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open ReductionLanguages CircuitEncoding

theorem standard_count : ∃f : Input→ℕ,SharpP f ∧ ∀w (C : Circuit (Fin w)),
    f (Fields.word (word C))=Nat.card {x : Fin w→Bool // C.eval x=true}:=by
  obtain ⟨V,eq⟩:=fixed_verifier false
  refine ⟨ReductionLanguages.paths V 1 1,paths_sharp ..,fun w C=>?_⟩
  unfold ReductionLanguages.paths;rw [eq]
  apply Nat.card_congr (assignmentEquiv C _ ?_).symm
  change w≤1*((word C).length+1)^1;rw [pow_one,one_mul];exact (pinned C).trans (Nat.le_succ _)

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.standard_count


