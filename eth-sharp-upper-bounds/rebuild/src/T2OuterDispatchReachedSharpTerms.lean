import T2OuterDispatchSharpRowLog
import T2OuterDispatchReachDomain

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open SharpETH.GeneralSender.ClauseBank
open SharpETH.Compact.NativeIncidenceEnvelope (Query)

/-- Every true reached score and final query has at most
a polylogarithmic number of actual pre-normalization terms per row.
Zero basis digits do not emit term records, even though their addresses
can still occur in the packed basis file. -/
theorem realized_raw_sharp_term_rows (k : Nat) (hk : 0<k) (q : SharpETH.Compact.NativeIncidenceEnvelope.Query)
    (h : RealizedLeafRawQuery k q) (hn : 2≤q.n) :
    ∀ r∈q.rows, r.length≤rawTermBudgetCoeff k*(Nat.clog 2 q.n)^rawTermExponent k := by
  obtain ⟨x,scope,p,hs⟩ := h
  let s := chargedLeafPlan x p
  have d := actual_plan_measured_density k hk x scope p
  have b : s.B=certifiedB k s.table.n := rfl
  change (∃ j : Fin (3*s.table.n), ∃ i : Fin s.limit,
    q=withBasisScore (activeAt s j i).request (activeAt s j i).frames) ∨
    q=withBasisFinal s.final s.final.selectedRows at hs
  rcases hs with ⟨j,i,e⟩|e
  · rw [e] at hn ⊢
    exact actual_score_sharp_log_cap s hn b d j i
  · rw [e] at hn ⊢
    exact actual_final_sharp_log_cap s hn b d

#print axioms realized_raw_sharp_term_rows
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer
