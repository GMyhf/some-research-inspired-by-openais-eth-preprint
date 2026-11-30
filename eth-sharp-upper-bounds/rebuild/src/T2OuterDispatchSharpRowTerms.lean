import T2OuterDispatchPhysicalQueryEnvelope

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryCode
open ETHSharpOuter.BinaryTanner
open scoped BigOperators

private theorem len_flat_ofFn {α β : Type} (n : Nat) (a : Fin n→α) (f : α→List β) :
    ((List.ofFn a).flatMap f).length = ∑ i : Fin n, (f (a i)).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatMap_cons,List.length_append,Fin.sum_univ_succ]
    rw [ih]

private theorem actual_basis_bit {k : Nat} (s : BankContext k)
    (cap : 2*s.clauses.length≤2^(s.w+1)) (r : BooleanRow s) (i : Fin s.clauses.length) :
    (s.job (s.basisDigit cap r i)).d.bit = r i := by
  change decide ((2*i.val+(r i).toNat)%2=1)=r i
  have h : (r i).toNat<2 := by cases r i <;> decide
  have hh : (2*i.val+(r i).toNat)%2=(r i).toNat := by omega
  rw [hh]
  cases r i <;> decide

/-- The concrete coefficient receiver emits no records at zero bits.
This bounds the physical pre-normalization output, not its parity support. -/
theorem actual_basis_row_size_by_weight {k : Nat} (s : BankContext k)
    (cap : 2*s.clauses.length≤2^(s.w+1)) (r : BooleanRow s) :
    (s.rowTerms (s.basisFrame cap r)).length≤2^k*weight r := by
  unfold BankContext.rowTerms BankContext.basisFrame
  rw [len_flat_ofFn]
  have unit (i : Fin s.clauses.length) :
      ((s.job (s.basisDigit cap r i)).supports).length ≤ (if r i=true then 2^k else 0) := by
    have h := actual_row_terms_length s [s.basisDigit cap r i]
    by_cases z : r i=true
    · rw [if_pos z]
      simpa [BankContext.rowTerms] using h
    · simp [DigitClause.supports,actual_basis_bit,z]
  calc
    _ ≤ ∑ i : Fin s.clauses.length, if r i=true then 2^k else 0 :=
      Finset.sum_le_sum (fun i _=>unit i)
    _ = _ := by
      rw [weight_eq_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : r i=true
      · simp [h]
      · simp [h]

theorem physically_selected_basis_row_polylog_input {k q : Nat} (s : MeasuredHistory k)
    (hB : 0<s.B) (order : Fin q ≃ Rows s.table.clauses.length s.B)
    (r : List (Finset (Fin s.table.n)))
    (hr : r∈(selectedFrameData s hB order).map s.table.rowTerms) :
    r.length≤2^k*degreeBound s.table.clauses.length s.B := by
  obtain ⟨ds, hd, rfl⟩ := List.mem_map.mp hr
  unfold selectedFrameData BankContext.basisFrames at hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
  rw [List.mem_ofFn] at hc
  obtain ⟨j,rfl⟩ := hc
  exact (actual_basis_row_size_by_weight s.table s.cap _).trans
    (Nat.mul_le_mul_left _ (row_sparsity _ _ s.table.inhabitedBank hB (order j)))

def GreedyPlan.sharpRowTermCap {k : Nat} (s : GreedyPlan k) : Nat :=
  2^k * max (degreeBound s.table.clauses.length s.B)
    (distanceDenom s.table.clauses.length s.B)

theorem actual_score_sharp_row_terms {k : Nat} (s : GreedyPlan k)
    (j : Fin (3*s.table.n)) (i : Fin s.limit)
    (row : List (Finset (Fin s.table.n)))
    (h : row ∈ (withBasisScore (activeAt s j i).request (activeAt s j i).frames).rows) :
    row.length≤s.sharpRowTermCap := by
  let a := activeAt s j i
  change row ∈ a.frames.map a.request.table.rowTerms ++
    ((a.request.candidate::a.request.accepted).map
      (fun r=>a.request.table.radixWord a.request.packet.slots r a.request.cap)).map
      a.request.table.rowTerms at h
  rcases List.mem_append.mp h with h|h
  · unfold ActiveGreedy.frames GreedyPlan.basisFrames at h
    exact (physically_selected_basis_row_polylog_input _ _ _ _ h).trans
      (Nat.mul_le_mul_left _ (le_max_left _ _))
  · obtain ⟨ds, hd, rfl⟩ := List.mem_map.mp h
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hd
    refine (actual_row_terms_length _ _).trans (Nat.mul_le_mul_left _ ?_)
    have h := le_max_right (degreeBound s.table.clauses.length s.B)
      (distanceDenom s.table.clauses.length s.B)
    simp only [BankContext.radixWord,List.length_map,List.length_range]
    exact h

theorem actual_final_sharp_row_terms {k : Nat} (s : GreedyPlan k)
    (row : List (Finset (Fin s.table.n)))
    (h : row ∈ (withBasisFinal s.final s.final.selectedRows).rows) :
    row.length≤s.sharpRowTermCap := by
  rw [s.finalRows] at h
  let f := s.final
  change row ∈ (s.basisFrames f.req _ _).map f.req.table.rowTerms ++
    (f.req.accepted.map (fun r=>f.req.table.radixWord f.req.packet.slots r f.req.cap)).map
      f.req.table.rowTerms at h
  rcases List.mem_append.mp h with h|h
  · unfold GreedyPlan.basisFrames at h
    exact (physically_selected_basis_row_polylog_input _ _ _ _ h).trans
      (Nat.mul_le_mul_left _ (le_max_left _ _))
  · obtain ⟨ds, hd, rfl⟩ := List.mem_map.mp h
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hd
    refine (actual_row_terms_length _ _).trans (Nat.mul_le_mul_left _ ?_)
    have h := le_max_right (degreeBound s.table.clauses.length s.B)
      (distanceDenom s.table.clauses.length s.B)
    simp only [BankContext.radixWord,List.length_map,List.length_range]
    exact h

#print axioms actual_basis_row_size_by_weight
#print axioms physically_selected_basis_row_polylog_input
#print axioms actual_score_sharp_row_terms
#print axioms actual_final_sharp_row_terms
end SharpETH.GeneralSender.ClauseBank
