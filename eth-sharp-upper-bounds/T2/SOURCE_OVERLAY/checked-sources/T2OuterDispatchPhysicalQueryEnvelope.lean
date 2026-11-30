import T2OuterDispatchTermBoundsCombined
import T2OuterDispatchQueryBounds
import T2OuterDispatchRawQuerySize

set_option autoImplicit false
noncomputable section
namespace SharpETH.GeneralSender.ClauseBank
open SharpETH.Compact.NativeIncidenceEnvelope

/-- The physical ABI size and degree controls used to specialize the high
parity solver. The row lists are pre-normalization and not mathematical
proxies for emitted data. -/
structure ActualQueryEnvelope (q : Query) (k n b : Nat) : Prop where
  vars : q.n = n
  rows : q.rows.length≤6*n
  terms : ∀ row∈q.rows,row.length≤b
  degree : ∀ row∈q.rows, ∀ t∈row,t.card≤k
  bytes : q.input.length+1 ≤ 2*n+2+(6*n)*(2*b*(2*n+1)+1)

def GreedyPlan.rowTermCap {k : Nat} (s : GreedyPlan k) : Nat :=
  2^k * max s.table.clauses.length (ETHSharpOuter.BinaryCodeParams.distanceDenom
    s.table.clauses.length s.B)

theorem actual_score_envelope {k : Nat} (s : GreedyPlan k)
    (density : s.table.clauses.length≤s.table.n*s.B) (j : Fin (3*s.table.n)) (i : Fin s.limit) :
    let a := activeAt s j i
    ActualQueryEnvelope (withBasisScore a.request a.frames) k s.table.n s.rowTermCap := by
  let a := activeAt s j i
  let q := withBasisScore a.request a.frames
  have h : q.rows.length≤6*s.table.n := (dense_actual_rows_le_six s density).1 j i
  have e : q.n=s.table.n := rfl
  have terms : ∀ row∈q.rows,row.length≤s.rowTermCap := by
    intro row hr
    unfold q ActiveGreedy.frames GreedyPlan.basisFrames selectedFrameData at hr
    exact actual_score_row_terms_bound a.request _ row hr
  refine ⟨e,h,terms,?_,?_⟩
  · exact fun row hr t ht=>actual_score_term_degree a.request a.frames row hr t ht
  · simpa only [e] using actual_query_bytes_bound q (6*s.table.n) s.rowTermCap h terms

theorem actual_final_envelope {k : Nat} (s : GreedyPlan k)
    (density : s.table.clauses.length≤s.table.n*s.B) :
    ActualQueryEnvelope (withBasisFinal s.final s.final.selectedRows) k s.table.n s.rowTermCap := by
  let f := s.final
  let q := withBasisFinal f f.selectedRows
  have h : q.rows.length≤6*s.table.n := (dense_actual_rows_le_six s density).2
  have e : q.n=s.table.n := rfl
  have terms : ∀ row∈q.rows,row.length≤s.rowTermCap := by
    intro row hr
    change row∈(withBasisFinal s.final s.final.selectedRows).rows at hr
    rw [s.finalRows] at hr
    unfold GreedyPlan.basisFrames selectedFrameData at hr
    exact actual_final_row_terms_bound f _ row hr
  refine ⟨e,h,terms,?_,?_⟩
  · exact fun row hr t ht=>actual_final_term_degree f f.selectedRows row hr t ht
  · simpa only [e] using actual_query_bytes_bound q (6*s.table.n) s.rowTermCap h terms

#print axioms actual_score_envelope
#print axioms actual_final_envelope
end SharpETH.GeneralSender.ClauseBank