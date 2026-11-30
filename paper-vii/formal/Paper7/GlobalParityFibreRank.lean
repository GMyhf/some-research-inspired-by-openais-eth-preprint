import Paper7.GlobalParityFibreCounter

/-! The concrete measured count is the source's chronological fibre
rank under any injective finite variable numbering. -/
namespace Paper7.GlobalParityFibreRank
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedCompactRank GlobalParityChronologicalRanks
open GlobalParityFlattenPositions GlobalParityClauseIndex GlobalParityFibreCounter GlobalParityPublicBlocks
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter
theorem range_ (b:ℕ→Bool) (u n:ℕ):
    ((List.range n).filter (fun j=>b j && decide (j<u))).length=rank b (min u n):=by
  induction n with
  | zero=>rw [Nat.min_zero];rfl
  | succ n ih=>
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h:n<u
    · rw [Nat.min_eq_right h.le,Nat.min_eq_right h,step];cases z:b n <;>simp [z,h]
    · have bound:u≤n:=by omega
      rw [Nat.min_eq_left bound,Nat.min_eq_left (by omega)];simp [h]
theorem counted (F:CNF V) [DecidableEq V] (ids:V→ℕ) (inject:Function.Injective ids) (x:V) (u:ℕ):
    amount (ids x) u (List.ofFn (atom F ids))=rank (flag F x) (min u (total F)):=by
  rw [amount,List.ofFn_eq_map,List.filter_map,List.length_map]
  rw [←range_,←List.map_coe_finRange,List.filter_map,List.length_map]
  apply congrArg List.length;apply List.filter_congr;intro j _
  rw [Function.comp_apply,Function.comp_apply]
  change decide (ids (owner F ((numbering F).symm j))=ids x ∧ j.val<u)=(flag F x j.val && decide (j.val<u))
  simp only [inject.eq_iff,GlobalParityChronologicalRanks.flag,dif_pos j.isLt];by_cases h:owner F ((numbering F).symm j)=x <;>simp [h]
theorem measured (F:CNF V) [DecidableEq V] (ids:V→ℕ) (inject:Function.Injective ids) (m:ℕ→Bool)
    (P:Blocks Item k) (v:Fin k→ℕ) (same:P.denote (value_ m) v=List.ofFn (atom F ids)) (a t:Term k) (x:V)
    (target:a.eval v=ids x) (room:t.eval v≤total F):
    ((count P a t).text v).length=rank (flag F x) (t.eval v):=by
  rw [actual m,same,target,counted F ids inject,Nat.min_eq_left room]
#print axioms measured
end Paper7.GlobalParityFibreRank

