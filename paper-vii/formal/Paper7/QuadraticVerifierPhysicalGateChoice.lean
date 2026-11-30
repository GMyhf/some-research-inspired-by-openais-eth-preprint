import Paper7.QuadraticVerifierPhysicalGateBatches

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter

def Transfer (F : Family k) (v : Fin k→ℕ) (P Q : (ℤ→Bool)→Prop) (hit : Prop):Prop:=
  ∀m,P m→let r:=rows 0 m (F.rows v)
    P r ∧ (Q m ∨ hit→Q r)

theorem search_loop (N : Term k) (F : Family (k+1)) (v : Fin k→ℕ) (P Q : (ℤ→Bool)→Prop) (hit : ℕ→Prop)
    (each_ : ∀i<N.eval v,Transfer F (CounterCode.Stmt.Emitter.extend v i) P Q (hit i)):
    Transfer (.each N F) v P Q (∃i<N.eval v,hit i):=by
  intro m init
  let inv:=fun j out=>P out ∧ (Q m ∨ (∃i<j,hit i)→Q out)
  apply loop N F v m inv
  · refine ⟨init,?_⟩;rintro (a|⟨i,hi,_⟩)
    · exact a
    · omega
  · intro i hi old prior
    obtain ⟨new_,retain⟩:=each_ i hi old prior.1
    refine ⟨new_,?_⟩;intro proof
    rcases proof with previous|⟨j,hj,yes⟩
    · exact retain (Or.inl (prior.2 (Or.inl previous)))
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with smaller|rfl
      · exact retain (Or.inl (prior.2 (Or.inr ⟨j,smaller,yes⟩)))
      · exact retain (Or.inr yes)

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.search_loop
