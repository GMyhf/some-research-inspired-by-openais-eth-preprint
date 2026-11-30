import T2OuterDispatchReachedSharpTerms
import T2RightHighKernelSharp

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open SharpETH.GeneralSender.ClauseBank
open SharpETH.HighLaunch


/-- The genuinely emitted score or final parity query has at most 6n
rows and all its pre-normalization monomials have arity at most k. -/
theorem realized_raw_rows_and_arity (k : Nat) (hk : 0 < k) (q : SharpETH.Compact.NativeIncidenceEnvelope.Query)
    (h : RealizedLeafRawQuery k q) :
    q.rows.length ≤ 6*q.n ∧
      (∀ row ∈ q.rows, ∀ t ∈ row, t.card ≤ k) := by
  obtain ⟨x,scope,p,hq⟩ := h
  let s := chargedLeafPlan x p
  have density := actual_plan_measured_density k hk x scope p
  change (∃ j : Fin (3*s.table.n), ∃ i : Fin s.limit,
    q=withBasisScore (activeAt s j i).request (activeAt s j i).frames) ∨
    q=withBasisFinal s.final s.final.selectedRows at hq
  rcases hq with ⟨j,i,e⟩ | e
  · subst q
    let env := actual_score_envelope s density j i
    exact ⟨env.rows,env.degree⟩
  · subst q
    let env := actual_final_envelope s density
    exact ⟨env.rows,env.degree⟩

/-- The two numerical kernel parameters are fixed from k before seeing the
leaf, query, trial rank, or high assignment. The term bound is for the
actual raw query, before any normalization or residual restriction. -/
theorem actual_tanner_raw_sharp_syntax (k : Nat) (hk : 0 < k)
    (x : BareParityInput) (h : RealizedLeafRawQuery k x.q) (hn : 2 ≤ x.q.n) :
    RawSharpSyntax k (rawTermBudgetCoeff k) (rawTermExponent k) x := by
  obtain ⟨rows,arity⟩ := realized_raw_rows_and_arity k hk x.q h
  let L := rawTermBudgetCoeff k*(Nat.clog 2 x.q.n)^rawTermExponent k
  exact ⟨rows,L,⟨realized_raw_sharp_term_rows k hk x.q h hn,arity⟩,le_rfl⟩

#print axioms realized_raw_rows_and_arity
#print axioms actual_tanner_raw_sharp_syntax
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer
