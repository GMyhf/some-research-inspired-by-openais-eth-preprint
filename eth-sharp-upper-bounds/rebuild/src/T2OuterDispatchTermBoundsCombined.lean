import ClauseBasisLive

set_option autoImplicit false
noncomputable section
namespace SharpETH.GeneralSender.ClauseBank

private theorem coded_term_degree {n : Nat} (c : {a : Nat // a/2<n})
    (S U : Finset (Fin n)) (h : U ∈ codedTerms n c.val c.property S) :
    U.card ≤ S.card+1 := by
  let v : Fin n := ⟨c.val/2,c.property⟩
  change U ∈ (if decide (c.val%2=1) then [S,S∪{v}] else [S∪{v}]) at h
  by_cases b : c.val%2=1
  · simp [b] at h
    rcases h with rfl|rfl
    · exact Nat.le_succ _
    · exact Finset.card_insert_le v S
  · simp [b] at h
    subst U
    exact Finset.card_insert_le v S

private theorem fold_term_degree {n : Nat} (cs : List {a : Nat // a/2<n})
    (L : List (Finset (Fin n))) (b : Nat)
    (small : ∀ S∈L,S.card≤b) (U : Finset (Fin n))
    (member : U ∈ cs.foldl (fun ts c => ts.flatMap (codedTerms n c.val c.property)) L) :
    U.card ≤ b+cs.length := by
  induction cs generalizing L b with
  | nil => simpa using small U member
  | cons c cs ih =>
    simp only [List.foldl_cons] at member
    have step (S : Finset (Fin n)) (h : S∈L.flatMap (codedTerms n c.val c.property)) :
        S.card≤b+1 := by
      obtain ⟨V,hV,hS⟩ := List.mem_flatMap.mp h
      exact (coded_term_degree c V S hS).trans (Nat.add_le_add_right (small V hV) 1)
    have bound := ih _ _ step member
    simp only [List.length_cons]
    omega

private theorem digit_term_degree {k : Nat} (s : DigitClause k) (U : Finset (Fin s.n))
    (member : U∈s.supports) : U.card≤k := by
  unfold DigitClause.supports at member
  split at member
  · change U∈s.job.clause.codes.foldl (fun ts c=>
      ts.flatMap (codedTerms s.n c.val c.property)) [∅] at member
    have w := fold_term_degree s.job.clause.codes [∅] 0 (by simp) U member
    exact (by simpa using w : U.card≤s.job.clause.codes.length).trans s.job.clause.width
  · simp at member

private theorem digit_terms_length {k : Nat} (s : DigitClause k) :
    s.supports.length≤2^k := by
  unfold DigitClause.supports
  split
  · have w := pending_length s.job.clause.base s.job.clause.codes.length
    simpa [BoundedClause.Pending, BoundedClause.stateTerms,FixedClause.base] using w
  · simp

theorem actual_row_term_degree {k : Nat} (s : BankContext k) (ds : List s.Digit)
    (U : Finset (Fin s.n)) (member : U∈s.rowTerms ds) : U.card≤k := by
  obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp member
  exact digit_term_degree (s.job d) U hd

theorem actual_row_terms_length {k : Nat} (s : BankContext k) (ds : List s.Digit) :
    (s.rowTerms ds).length≤2^k*ds.length := by
  induction ds with
  | nil => simp [BankContext.rowTerms]
  | cons d ds ih =>
    unfold BankContext.rowTerms at *
    rw [List.flatMap_cons]
    rw [List.length_append,List.length_cons,Nat.mul_succ]
    have p := digit_terms_length (s.job d)
    omega

theorem actual_score_term_degree {k : Nat} (s : MeasuredHistory k) (bs : List (List s.table.Digit))
    (row : List (Finset (Fin s.table.n))) (hr : row∈(withBasisScore s bs).rows)
    (S : Finset (Fin s.table.n)) (hS : S∈row) : S.card≤k := by
  change row ∈ bs.map s.table.rowTerms ++ s.packet.history.frames.map s.table.rowTerms at hr
  rcases List.mem_append.mp hr with h|h
  all_goals
    obtain ⟨ds,_,rfl⟩ := List.mem_map.mp h
    exact actual_row_term_degree s.table ds S hS

theorem actual_final_term_degree {k : Nat} (s : FinalJob k) (bs : List (List s.req.table.Digit))
    (row : List (Finset (Fin s.req.table.n))) (hr : row∈(withBasisFinal s bs).rows)
    (S : Finset (Fin s.req.table.n)) (hS : S∈row) : S.card≤k := by
  change row ∈ bs.map s.req.table.rowTerms ++
    (s.req.accepted.map (fun r=>s.req.table.radixWord s.req.packet.slots r s.req.cap)).map
      s.req.table.rowTerms at hr
  rcases List.mem_append.mp hr with h|h
  all_goals
    obtain ⟨ds,_,rfl⟩ := List.mem_map.mp h
    exact actual_row_term_degree s.req.table ds S hS

#print axioms actual_row_term_degree
#print axioms actual_row_terms_length
#print axioms actual_score_term_degree
#print axioms actual_final_term_degree
end SharpETH.GeneralSender.ClauseBank
namespace SharpETH.GeneralSender.ClauseBank

/-- A true sender row is from either the original clause-indexed basis or the
radix trial menu. Its emitted term count is controlled before normalization,
including duplicate monomials. -/
theorem actual_score_row_terms_bound {k : Nat} (s : MeasuredHistory k)
    (rs : List (BooleanRow s.table))
    (row : List (Finset (Fin s.table.n)))
    (hr : row∈(withBasisScore s (s.table.basisFrames s.cap rs)).rows) :
    row.length≤2^k*max s.table.clauses.length s.packet.slots := by
  change row ∈ (s.table.basisFrames s.cap rs).map s.table.rowTerms ++
    ((s.candidate::s.accepted).map (fun r=>s.table.radixWord s.packet.slots r s.cap)).map
      s.table.rowTerms at hr
  rcases List.mem_append.mp hr with h|h
  · obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp h
    change ds∈rs.map (s.table.basisFrame s.cap) at hd
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hd
    refine (actual_row_terms_length _ _).trans (Nat.mul_le_mul_left _ ?_)
    simp [BankContext.basisFrame]
  · obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp h
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hd
    refine (actual_row_terms_length _ _).trans (Nat.mul_le_mul_left _ ?_)
    simp [BankContext.radixWord]

theorem actual_final_row_terms_bound {k : Nat} (f : FinalJob k)
    (rs : List (BooleanRow f.req.table))
    (row : List (Finset (Fin f.req.table.n)))
    (hr : row∈(withBasisFinal f (f.req.table.basisFrames f.req.cap rs)).rows) :
    row.length≤2^k*max f.req.table.clauses.length f.req.packet.slots := by
  change row ∈ (f.req.table.basisFrames f.req.cap rs).map f.req.table.rowTerms ++
    (f.req.accepted.map (fun r=>f.req.table.radixWord f.req.packet.slots r f.req.cap)).map
      f.req.table.rowTerms at hr
  rcases List.mem_append.mp hr with h|h
  · obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp h
    change ds∈rs.map (f.req.table.basisFrame f.req.cap) at hd
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hd
    refine (actual_row_terms_length _ _).trans (Nat.mul_le_mul_left _ ?_)
    simp [BankContext.basisFrame]
  · obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp h
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hd
    refine (actual_row_terms_length _ _).trans (Nat.mul_le_mul_left _ ?_)
    simp [BankContext.radixWord]

#print axioms actual_score_row_terms_bound
#print axioms actual_final_row_terms_bound
end SharpETH.GeneralSender.ClauseBank
