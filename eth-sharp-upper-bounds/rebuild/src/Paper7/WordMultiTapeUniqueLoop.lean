import Paper7.WordMultiTapeTableauEnumeration

/-! A deterministic bounded loop can execute exactly one matching
public size. This is computation, with no additional witness choice. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter

theorem range_only (f : ℕ→List α) (N L : ℕ) (within : L<N) :
    (List.range N).flatMap (fun i=>if i=L then f i else [])=f L:=by
  induction N with
  | zero=>omega
  | succ N ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    by_cases last_:L=N
    · subst L
      have empty_ : (List.range N).flatMap (fun i=>if i=N then f i else [])=[]:=by
        apply List.flatMap_eq_nil_iff.mpr
        intro i hi
        exact if_neg (Nat.ne_of_lt (List.mem_range.mp hi))
      rw [empty_,if_pos rfl,List.nil_append]
    · have earlier:L<N:=by omega
      rw [ih earlier,if_neg (Ne.symm last_),List.append_nil]

#print axioms range_only
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
