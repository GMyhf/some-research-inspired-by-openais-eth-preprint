import Paper7.FinitePrecisionIndexedCNF
import Paper7.FinitePrecisionPublicFile

/-! Count actual clause/literal visits and charge binary address work in
the final-index gate traversal. Every gate visit includes an increment. -/

namespace Paper7.IndexedCNF

open BitStream GateStream SharedCircuit DefinitionalCNF
variable {I:Type} {n:ℕ}

def rippleColumns (r:Run) (W:ℕ):=(r.visits+r.literals)*W

theorem literal_budget {V:Type} (F:CNF V) (k:ℕ) (h:∀c∈F,c.length≤k) :
    (F.map List.length).sum≤F.length*k := by
  induction F with
  | nil=>simp
  | cons c F ih=>
    have hc:=h c (by simp)
    have ht:=ih (fun d hd=>h d (by simp [hd]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul];omega

theorem nand_work (a:Codec I) (p:Program (BoolGate I) n) (o:Fin n) :
    let r:=raw a (@DefinitionalCNF.gateClauses I) p o
    r.visits=n ∧ r.clauses≤3*n ∧ r.literals≤9*n ∧ rippleColumns r (addressWidth n)≤10*n*addressWidth n := by
  let W:=addressWidth n
  let tail:=chunks (a.either (address n)).put [[(.inr o,true)]] [false]
  have h:=traversal a W (@DefinitionalCNF.gateClauses I) p (low W 0 []) tail
  rw [nand_whole] at h
  let r:=raw a (@DefinitionalCNF.gateClauses I) p o
  change r.visits=n ∧ r.clauses=(DefinitionalCNF.encode p).length ∧ r.literals=_ at h
  have hc:=(h.2.1.le.trans (clause_count p))
  have hl:=h.2.2.le.trans (literal_budget _ 3 (clause_width p))
  have rr:r.literals≤9*n:=by have:=clause_count p; omega
  refine ⟨h.1,hc,rr,?_⟩
  change (r.visits+r.literals)*addressWidth n≤_
  exact Nat.mul_le_mul_right _ (by rw [h.1];omega)

theorem truth_work (a:Codec I) (p:Program (TruthCNF.Gate I) n) (o:Fin n) :
    let r:=raw a (@TruthCNF.gateClauses I) p o
    r.visits=n ∧ r.clauses≤4*n ∧ r.literals≤12*n ∧ rippleColumns r (addressWidth n)≤13*n*addressWidth n := by
  let W:=addressWidth n
  let tail:=chunks (a.either (address n)).put [[(.inr o,true)]] [false]
  have h:=traversal a W (@TruthCNF.gateClauses I) p (low W 0 []) tail
  rw [truth_whole] at h
  let r:=raw a (@TruthCNF.gateClauses I) p o
  change r.visits=n ∧ r.clauses=(TruthCNF.encode p).length ∧ r.literals=_ at h
  have hc:=(h.2.1.le.trans (TruthCNF.clause_count p))
  have hl:=h.2.2.le.trans (literal_budget _ 3 (TruthCNF.clause_width p))
  have rr:r.literals≤12*n:=by have:=TruthCNF.clause_count p;omega
  refine ⟨h.1,hc,rr,?_⟩
  change (r.visits+r.literals)*addressWidth n≤_
  exact Nat.mul_le_mul_right _ (by rw [h.1];omega)

#print axioms nand_work
#print axioms truth_work

end Paper7.IndexedCNF
