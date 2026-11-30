import Paper7.DegreeThreeBaseLocal

/-! Recover the unique clause order of an arbitrary actual spanning
tour in the literal base graph. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Base
open Equiv
open scoped Classical
variable {n m:ℕ}

theorem forced (t:(graph n m).Tour) (v:Vertex n m)
    (none:∀e:Extra n m,extraSource e≠v):t.next v=next (fun _=>0) v:=by
  rcases outgoing t v with h|⟨e,hs,_⟩
  · exact h
  · exact False.elim (none e hs)

theorem variable_step (t:(graph n m).Tour) (v:Fin n):
    t.next (variable_ v 0)=variable_ v 1:=by
  rcases outgoing t (variable_ v 0) with h|⟨e,hs,hd⟩
  · exact h.trans (variable_next _ v)
  · rcases e with w|⟨c,i⟩
    · have eq: w=v:=(Prod.mk.inj (Sum.inl.inj hs)).1
      subst w
      exact hd
    · cases hs

theorem variable_finish (t:(graph n m).Tour) (v:Fin n):
    t.next (variable_ v 1)=afterVariable v:=by
  refine (forced t (variable_ v 1) ?_).trans (variable_exit _ v)
  rintro (w|⟨c,i⟩) h
  · exact (by decide:(0:Fin 2)≠1) (Prod.mk.inj (Sum.inl.inj h)).2
  · cases h

theorem clause_finish (t:(graph n m).Tour) (c:Fin m):
    t.next (clause c 5)=afterClause c:=by
  refine (forced t (clause c 5) ?_).trans (clause_exit _ c)
  rintro (v|⟨d,k⟩) h
  · cases h
  · exact alt_not_last k (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2

theorem connector_forced (t:(graph n m).Tour) (i:Fin 3):
    t.next (connector i)=next (fun _=>0) (connector i):=by
  apply forced
  rintro (v|⟨c,k⟩) h <;>cases h

theorem pattern_next (t:(graph n m).Tour) (c:Fin m) (j:Fin 3)
    (pattern:Clause.pattern t.next (clauseEmbedding c) j)
    (i:Fin 12) (last:i≠5):t.next (clause c i)=clause c (clauseNext j i):=by
  rcases local_edges t c with ⟨h0,h1,h2,h3,h4,h6,h7,h8,h9,h10,h11,q1,q3,q5⟩
  fin_cases j <;>fin_cases i <;>
    simp_all [Clause.pattern,clauseNext,clauseEmbedding]

def recoveredChoice (t:(graph n m).Tour) (c:Fin m):Fin 3:=
  Classical.choose (literal_pattern t c)

theorem recovered_pattern (t:(graph n m).Tour) (c:Fin m):
    Clause.pattern t.next (clauseEmbedding c) (recoveredChoice t c):=
  Classical.choose_spec (literal_pattern t c)

theorem recovered_next (t:(graph n m).Tour):t.next=next (recoveredChoice t):=by
  ext v
  rcases v with ⟨v,i⟩|(⟨c,i⟩|i)
  · fin_cases i
    · exact (variable_step t v).trans (variable_next _ v).symm
    · exact (variable_finish t v).trans (variable_exit _ v).symm
  · change t.next (clause c i)=next (recoveredChoice t) (clause c i)
    by_cases last:i=5
    · subst i
      exact (clause_finish t c).trans (clause_exit _ c).symm
    · exact (pattern_next t c _ (recovered_pattern t c) i last).trans
        (clause_at _ c i last).symm
  · change t.next (connector i)=next (recoveredChoice t) (connector i)
    rw [connector_forced]
    fin_cases i
    · exact (connector_next (n:=n) (fun _=>0) (0:Fin 2)).trans (connector_next _ (0:Fin 2)).symm
    · exact (connector_next (n:=n) (fun _=>0) (1:Fin 2)).trans (connector_next _ (1:Fin 2)).symm
    · exact (connector_last (n:=n) (fun _=>0)).trans (connector_last _).symm

end Paper7.DegreeThreeHamiltonian.Base
#print axioms Paper7.DegreeThreeHamiltonian.Base.recovered_next
