import Paper7.GraphExactThreeOriginal

/-! Direct padding budgets at the original sparse graph sizes. -/
namespace Paper7.GraphExactThree
open PermanentEncoding GraphEdgeLists HamiltonianPolynomial CNFCloning
open scoped Classical
set_option maxRecDepth 3000
set_option maxHeartbeats 700000
def Budget {V:Type} [Fintype V] [DecidableEq V] (F:DefinitionalCNF.CNF V) (a b:ℕ):Prop:=
  Fintype.card (Variables F)≤a ∧ (formula F).length≤b ∧
  (∀c∈formula F,c.length=3 ∧ (c.map Prod.fst).Nodup) ∧ ∀v,occurrences (formula F) v≤8

private theorem budget {V:Type} [Fintype V] [DecidableEq V] (F:DefinitionalCNF.CNF V) (n m a b:ℕ)
    (vars:Fintype.card V≤n) (rows:F.length≤m) (wid:∀c∈F,c.length≤3)
    (occ:∀v,occurrences F v≤3) (va:n+3*m≤a) (cl:8*m≤b):Budget F a b:=by
  obtain ⟨v,c,w,o⟩:=resources F wid 3 occ
  exact ⟨v.trans ((Nat.add_le_add vars (Nat.mul_le_mul_left 3 rows)).trans va),
    c.trans ((Nat.mul_le_mul_left 8 rows).trans cl),w,o⟩

variable {N : ℕ} (G:Fin N→Fin N→Bool)
variable (hout:∀v,(out G v).length≤3) (hin:∀v,(incoming G v).length≤3)
include hout hin

theorem sparse_hamiltonian (root:Fin N):
    Budget (graphFormula G root) (32016*N*(Nat.clog 2 N+1)+15) (68032*N*(Nat.clog 2 N+1)+32):=by
  obtain ⟨v,q,w,o⟩:=sparse_graph G root hout hin
  exact budget _ _ _ _ _ v q w o (by simp only [Nat.mul_assoc];omega) (by simp only [Nat.mul_assoc];omega)

theorem sparse_permanent:
    Budget (encode (MatchingCNF.formula (out G) (incoming G))) (312*N) (664*N):=by
  obtain ⟨_,v,q,w,o⟩:=MatchingCNF.sparse_bounds (out G) (incoming G) hout hin
    (HamiltonianCNF.support_card (src G) (out G) (mem_out G) hout)
  exact budget _ _ _ _ _ v q w o (by omega) (by omega)

end Paper7.GraphExactThree
#print axioms Paper7.GraphExactThree.sparse_hamiltonian
#print axioms Paper7.GraphExactThree.sparse_permanent
