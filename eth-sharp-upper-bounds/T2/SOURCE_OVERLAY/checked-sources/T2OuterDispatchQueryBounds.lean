import T2OuterDispatchGreedyWhole02

set_option autoImplicit false
noncomputable section
namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryCode ETHSharpOuter.PhysicalGreedy.Rounds

theorem greedy_history_length {k : Nat} (s : GreedyPlan k) (j : Nat) :
    (s.history j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (List.cons _ (s.history j)).length = j+1
    rw [List.length_cons,ih]

private theorem frames_length {k : Nat} (s : GreedyPlan k) (j i : Nat) (live : i<s.limit) :
    let request := s.measured j i live
    (s.basisFrames request rfl rfl).length = totalRows s.table.clauses.length s.B := by
  dsimp only
  change (selectedFrameData (s.measured j i live) s.Bpos s.rowOrder).length = _
  simp only [selectedFrameData,BankContext.basisFrames,List.length_map,List.length_ofFn]
  unfold totalRows basisOneSide
  ring

/-- The actual candidate query asks every initial row, all previous
selected rows and exactly one current row. -/
theorem dense_score_rows_exact {k : Nat} (x : ActiveGreedy k) :
    (withBasisScore x.request x.frames).rows.length =
      totalRows x.s.table.clauses.length x.s.B + (x.j+1) := by
  change ((x.frames.map x.request.table.rowTerms) ++
    ((x.request.candidate::x.request.accepted).map
      (fun r=>x.request.table.radixWord x.request.packet.slots r x.request.cap)).map
        x.request.table.rowTerms).length = _
  simp only [List.length_append,List.length_map,List.length_cons]
  have z : x.request.accepted.length=x.j := greedy_history_length x.s x.j
  have f : x.frames.length=totalRows x.s.table.clauses.length x.s.B :=
    frames_length x.s x.j x.i x.live
  rw [z,f]

/-- The physical final parity query does not carry the last tested
candidate. Its remaining rows are exactly those selected in 3n rounds. -/
theorem dense_final_rows_exact {k : Nat} (s : GreedyPlan k) :
    (withBasisFinal s.final s.final.selectedRows).rows.length =
      totalRows s.table.clauses.length s.B + 3*s.table.n := by
  change ((s.final.selectedRows.map s.final.req.table.rowTerms) ++
    (s.final.req.accepted.map (fun r=>
      s.final.req.table.radixWord s.final.req.packet.slots r s.final.req.cap)).map
        s.final.req.table.rowTerms).length = _
  simp only [List.length_append,List.length_map]
  have z : s.final.req.accepted.length=3*s.table.n :=
    greedy_history_length s (3*s.table.n)
  have f : s.final.selectedRows.length=totalRows s.table.clauses.length s.B := by
    rw [s.finalRows]
    exact frames_length s (3*s.table.n) 0 s.limitPos
  rw [z,f]

theorem dense_actual_rows_le_six {k : Nat} (s : GreedyPlan k)
    (h : s.table.clauses.length ≤ s.table.n*s.B) :
    (∀ j : Fin (3*s.table.n), ∀ i : Fin s.limit,
      let x := activeAt s j i
      (withBasisScore x.request x.frames).rows.length ≤ 6*s.table.n) ∧
    (withBasisFinal s.final s.final.selectedRows).rows.length ≤ 6*s.table.n := by
  have b := totalRows_le s.nPos s.table.inhabitedBank s.Bpos h
  constructor
  · intro j i
    dsimp only
    rw [dense_score_rows_exact]
    have hj := j.isLt
    change totalRows s.table.clauses.length s.B + (j.val+1) ≤ 6*s.table.n
    omega
  · rw [dense_final_rows_exact]
    omega

#print axioms greedy_history_length
#print axioms dense_score_rows_exact
#print axioms dense_final_rows_exact
#print axioms dense_actual_rows_le_six
end SharpETH.GeneralSender.ClauseBank
