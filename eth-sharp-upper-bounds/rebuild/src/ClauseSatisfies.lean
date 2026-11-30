import ClauseBasisSemantics

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryTanner

/-- Literal satisfaction on the original declared variable set, with exact
signed canonical address; no reordering, splitting or new variables. -/
def evalLiteral {n : Nat} (A : Finset (Fin n)) (c : {x : Nat // x/2<n}) : Bool :=
  decide ((⟨c.val/2,c.property⟩ : Fin n) ∈ A) == decide (c.val%2=1)

theorem literal_sat_is_not_violation {n : Nat} (A : Finset (Fin n))
    (c : {x : Nat // x/2<n}) : evalLiteral A c = !(gate A c) := by
  unfold evalLiteral gate
  cases (decide ((⟨c.val/2,c.property⟩ : Fin n) ∈ A)) <;>
    cases decide (c.val%2=1) <;> rfl

def BankContext.Satisfies {k} (s : BankContext k) (A : Finset (Fin s.n)) : Prop :=
  ∀ C∈s.clauses, ∃ c∈C, evalLiteral A c = true

open Classical in
theorem clause_sat_exact {k} (s : BankContext k) (A : Finset (Fin s.n)) :
    s.Satisfies A ↔ s.violated A=zeroWord := by
  constructor
  · intro hs
    funext i
    change ((s.clauses[i.val]'i.isLt).all (gate A)) = false
    obtain ⟨c,hc,ht⟩ := hs _ (List.getElem_mem i.isLt)
    rw [literal_sat_is_not_violation] at ht
    cases e : ((s.clauses[i.val]'i.isLt).all (gate A))
    · rfl
    · have ne := (List.all_eq_true.mp e) c hc
      simp [ne] at ht
  · intro hv C hC
    obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hC
    have hz := congrFun hv (⟨i,hi⟩ : Fin s.clauses.length)
    change (s.clauses[i]'hi).all (gate A) = false at hz
    rw [ei] at hz
    by_contra! none
    have all : C.all (gate A) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      have hfalse := none c hc
      rw [literal_sat_is_not_violation] at hfalse
      cases b : gate A c <;> simp_all
    rw [all] at hz
    contradiction

open Classical in
theorem initial_satisfied_count {k} (s : BankContext k) :
    s.satCount = (Finset.univ.filter s.Satisfies).card := by
  unfold BankContext.satCount
  congr 1
  ext A
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact (clause_sat_exact s A).symm

#print axioms literal_sat_is_not_violation
#print axioms clause_sat_exact
#print axioms initial_satisfied_count
end SharpETH.GeneralSender.ClauseBank
