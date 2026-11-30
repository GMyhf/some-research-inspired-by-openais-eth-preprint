import Paper7.DNNFOriginalPublicOriginDecode

/-! A normalized position is determined by a genuine source event and
its local offset, or by the final root bridge. The successive event
sizes are recovered from the number of leaves seen at that time. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins
open OrdinarySource

theorem append_at (left right : List α) (i : ℕ) (x : α) :
    (left++right)[i]?=some x ↔ left[i]?=some x ∨ ∃u,i=left.length+u ∧ right[u]?=some x:=by
  by_cases hit : i<left.length
  · rw [List.getElem?_append_left hit]
    constructor
    · exact Or.inl
    · rintro (h|⟨u,h,_⟩);exact h;omega
  · have lo:=Nat.le_of_not_gt hit
    rw [List.getElem?_append_right lo,List.getElem?_eq_none lo]
    simp only [reduceCtorEq,false_or]
    constructor
    · intro h;exact ⟨i-left.length,by omega,h⟩
    · rintro ⟨u,e,h⟩;simpa only [e,Nat.add_sub_cancel_left] using h

theorem scan_at (w : ℕ) (xs : List Bool) (s : State) (i : ℕ) (r : Row w) :
    (scan w xs s).1[i]?=some r ↔ ∃t,t<xs.length ∧ ∃j,i=(scan w (xs.take t) s).1.length+j ∧
      (step w (source xs t) (prior xs s t)).1[j]?=some r:=by
  induction xs generalizing s i with
  | nil=>simp [scan]
  | cons b xs ih=>
    simp only [scan,next_step,append_at,List.length_cons]
    constructor
    · rintro (first|⟨u,entr,later⟩)
      · refine ⟨0,by omega,i,by simp [scan],?_⟩;exact first
      · obtain ⟨t,ht,j,hj,h⟩:=(ih (advance s b) u).mp later
        refine ⟨t+1,by omega,j,?_,h⟩
        simp only [List.take_succ_cons,scan,next_step,List.length_append];omega
    · rintro ⟨t,ht,j,hj,h⟩;cases t with
      | zero=>exact Or.inl ((show i=j by simpa [scan] using hj) ▸ h)
      | succ t=>
        simp only [List.take_succ_cons,scan,next_step,List.length_append] at hj
        refine Or.inr ⟨(scan w (xs.take t) (advance s b)).1.length+j,by omega,?_⟩
        exact (ih _ _).mpr ⟨t,by omega,j,rfl,h⟩

theorem located (s : Shape V) (w i : ℕ) (r : Row w) :
    let xs:=postorder s
    let st:=history (source xs)
    (generate w xs)[i]?=some r ↔
      (∃t,t<xs.length ∧ ∃j,i=startAt w t (st t).next+j ∧ (step w (source xs t) (st t)).1[j]?=some r) ∨
      (∃j,i=startAt w xs.length (st xs.length).next+j ∧ (bridge w 0 none)[j]?=some r):=by
  let xs:=postorder s
  have good:=legal_tree s 0 []
  have final_ : (generate w xs)= (scan w xs ⟨0,[]⟩).1++bridge w 0 none:=by
    dsimp [xs];rw [generated,from_postorder]
  have finish:=(start_of w xs xs.length le_rfl good)
  rw [List.take_length] at finish
  change (generate w xs)[i]?=some r ↔ _
  rw [final_,append_at,scan_at,finish]
  apply or_congr_left
  constructor
  · rintro ⟨t,ht,j,pos,h⟩
    rw [start_of w xs t ht.le good] at pos
    exact ⟨t,ht,j,pos,by simpa only [xs,at_prefix (postorder s) t ht.le,prior] using h⟩
  · rintro ⟨t,ht,j,pos,h⟩
    refine ⟨t,ht,j,?_,?_⟩
    · rw [start_of w xs t ht.le good];exact pos
    · simpa only [xs,at_prefix (postorder s) t ht.le,prior] using h

theorem stage_at (w c : ℕ) (p : Option ℕ) (n : ℕ) (bound : n≤w) (i : ℕ) :
    (stages c p n bound)[i]?=(if h:i<n then some (.edge c p ⟨i,h.trans_le bound⟩) else none):=by
  induction n with
  | zero=>simp [stages]
  | succ n ih=>
    rw [stages];by_cases lo:i<n
    · have ix:i<(stages c p n (by omega : n≤w)).length:=by rw [stages_size];exact lo
      rw [List.getElem?_append_left ix,ih,dif_pos lo,dif_pos (Nat.lt_succ_of_lt lo)]
    · have far:(stages c p n (by omega : n≤w)).length ≤ i :=by rw [stages_size];omega
      rw [List.getElem?_append_right far,stages_size]
      by_cases eq_:i=n
      · subst i;simp
      · have big : ¬i<n+1:=by omega
        rw [dif_neg big,List.getElem?_eq_none (by simp;omega)]

theorem bridge_at (w c : ℕ) (p : Option ℕ) (i : ℕ) :
    (bridge w c p)[i]?=(if h:i<w then some (.edge c p ⟨i,h⟩) else if i=w then some (.lift p) else none):=by
  unfold bridge;by_cases lo:i<w
  · have ix:i<(stages c p w le_rfl).length:=by rw [stages_size];exact lo
    rw [List.getElem?_append_left ix,stage_at,dif_pos lo,dif_pos lo]
  · have far:(stages c p w le_rfl).length ≤ i :=by rw [stages_size];omega
    rw [List.getElem?_append_right far,stages_size,dif_neg lo]
    by_cases eq_:i=w
    · subst i;simp
    · rw [if_neg eq_,List.getElem?_eq_none (by simp;omega)]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.located
