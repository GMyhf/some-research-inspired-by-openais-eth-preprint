import Paper7.CircuitLanguageExactWidthSharpDecision

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
open Relativized CircuitEncoding FiniteThreshold ReductionLanguages
open scoped BigOperators

theorem list_sum (f : ℕ→Bool) (n : ℕ):((List.range n).map f).count true=∑i∈Finset.range n,(if f i then 1 else 0):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [List.range_succ,List.map_append,List.count_append,ih,Finset.sum_range_succ]
    cases h:f n <;>simp [h]

theorem entries_count (f : ℕ→Bool) (n : ℕ):
    ((List.range n).map f).count true=Nat.card {i : Fin n // f i=true}:=by
  classical
  rw [list_sum,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ=>if f i then 1 else 0) n).symm

def votes (c : Circuit (Fin w)):List Bool:=(Exhaust.questions (ExplicitFile.word c) w).map Exhaust.response
theorem vote_length (c : Circuit (Fin w)):(votes c).length=2^w:=by simp [votes,Exhaust.questions]
theorem vote (c : Circuit (Fin w)) (j : ℕ):
    Exhaust.response (Exhaust.query (ExplicitFile.word c) w j)=c.eval (digits w j):=by
  apply Bool.eq_iff_iff.mpr
  unfold Exhaust.response Exhaust.query Code.field
  rw [ShortWitness.pair_data,←ExplicitFile.observed];exact ExplicitFile.exact c _

noncomputable def acceptingCount (c : Circuit (Fin w)):=Nat.card {y : Fin w→Bool // c.eval y=true}
theorem vote_count (c : Circuit (Fin w)):(votes c).count true=acceptingCount c:=by
  let n:=2^w
  let f:=fun j : ℕ=>c.eval (digits w j)
  have list_:(votes c)=(List.range n).map f:=by
    simp only [votes,Exhaust.questions,List.map_map]
    exact congrArg ((List.range n).map ·) (funext (vote c))
  rw [list_,entries_count]
  apply Nat.card_congr
  exact ⟨fun j=>⟨digits w j.val.val,j.property⟩,fun y=>⟨⟨number y.val,number_lt _⟩,
      (by change c.eval (digits w (number y.val))=true;rw [show digits w (number y.val)=y.val from number_injective w (number_digits _ _ (number_lt _))];exact y.property)⟩,
    fun j=>Subtype.ext (Fin.ext (number_digits _ _ j.val.isLt)),
    fun y=>Subtype.ext (number_injective w (number_digits _ _ (number_lt y.val)))⟩

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.vote_count

