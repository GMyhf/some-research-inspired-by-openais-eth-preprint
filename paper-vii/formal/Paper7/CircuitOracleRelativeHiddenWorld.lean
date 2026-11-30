import Paper7.CircuitOracleRelativeHiddenVerifier
import Paper7.CircuitOracleRelativePadding
import Paper7.CircuitOracleRelativeCounts
import Paper7.CircuitOracleTheorems

namespace Paper7.CircuitLanguages.Relativized.Complexity.Hidden
open Preparation ReductionLanguages Filter
set_option maxHeartbeats 1400000

theorem member (A : Word→Bool) (k : ℕ):Complexity.NP A (language A (Fields.root k)):=by
  obtain ⟨C,d,bound⟩:=fixed k A
  refine ⟨⟨_,_,verifier k,C,d,bound⟩,1,1,?_⟩
  intro x
  let fit:Fields.root k x.1≤1*(x.1+1)^1:=by simpa using (RootMachine.at_most k x.1).trans (Nat.le_succ _)
  let E:=equivalence k A x fit
  constructor
  · rintro ⟨y,yes⟩;exact ⟨(E ⟨y,yes⟩).val,(E ⟨y,yes⟩).property⟩
  · rintro ⟨y,yes⟩;exact ⟨(E.symm ⟨y,yes⟩).val,(E.symm ⟨y,yes⟩).property⟩

theorem count (A : Word→Bool) (k : ℕ):Complexity.SharpP A (fun x=>Nat.card
    {y : Fin (Fields.root k x.1)→Bool // A (raw (Fields.bits x) (List.ofFn y))=true}):=by
  obtain ⟨C,d,bound⟩:=fixed k A
  refine ⟨⟨_,_,verifier k,C,d,bound⟩,1,1,?_⟩
  intro x
  have fit:Fields.root k x.1≤1*(x.1+1)^1:=by simpa using (RootMachine.at_most k x.1).trans (Nat.le_succ _)
  exact Nat.card_congr (equivalence k A x fit)

theorem square_not_strong : ¬Complexity.Strong Payload.squareOracle (language Payload.squareOracle Stage.Square.width):=by
  intro all_
  obtain ⟨_,_,M,T,C,solves,_,small⟩:=all_ (1/4) (by norm_num)
  exact Payload.square_exclusion M T C small solves

theorem failure : ¬U Payload.squareOracle:=by
  intro universal
  exact square_not_strong (universal _ (member _ 1))

theorem density_counterexample (α : ℝ) (pos : 0<α):∃L : Language,Complexity.NP Payload.squareOracle L ∧
    Padded.Density L α ∧ ¬Complexity.Strong Payload.squareOracle L:=
  PaddingTransfer.counterexample _ failure α pos

end Paper7.CircuitLanguages.Relativized.Complexity.Hidden
#print axioms Paper7.CircuitLanguages.Relativized.Complexity.Hidden.count
#print axioms Paper7.CircuitLanguages.Relativized.Complexity.Hidden.density_counterexample

