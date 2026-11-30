import Paper7.DNNFOriginalPublicOriginBits

/-! A finite search over real postorder times and the one-hot count of
preceding leaves returns every bit of the actual compressed row. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open OrdinarySource

theorem meaningful (pin : Pin) (j : ℕ) (opt : Option (Row w)) :
    read pin j opt=true ↔ ∃r,opt=some r ∧ digit pin j r=true:=by
  cases opt <;> simp [read]

def part (xs : List Bool) (w i : ℕ) (pin : Pin) (j t k : ℕ):=
  let pos:=startAt w t k
  decide (pos ≤ i) && signal xs w t (i-pos) pin j

def search (xs : List Bool) (w i : ℕ) (pin : Pin) (j : ℕ) :=
  (List.range (xs.length+1)).any (fun t=>(List.range (xs.length+1)).any
    (fun k=>lane (history (source xs) t) 0 k && part xs w i pin j t k))

theorem picked (xs : List Bool) (w i : ℕ) (pin : Pin) (j t : ℕ) (ht:t≤xs.length) :
    (List.range (xs.length+1)).any (fun k=>lane (history (source xs) t) 0 k && part xs w i pin j t k)=
      part xs w i pin j t (history (source xs) t).next:=by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,lane,decide_eq_true_eq]
  constructor
  · rintro ⟨k,_,eq_,h⟩;exact eq_ ▸ h
  · intro h;exact ⟨_,Nat.lt_succ_of_le ((history_names (source xs) t).1.trans ht),rfl,h⟩

theorem searched (s : Shape V) (w i : ℕ) (pin : Pin) (j : ℕ) :
    search (postorder s) w i pin j=read pin j ((generate w (postorder s))[i]?):=by
  let xs:=postorder s
  let st:=history (source xs)
  change search xs w i pin j=read pin j ((generate w xs)[i]?)
  apply Bool.eq_iff_iff.mpr
  rw [search,List.any_eq_true,meaningful]
  constructor
  · rintro ⟨t,ht,p⟩
    have valid:=Nat.le_of_lt_succ (List.mem_range.mp ht)
    rw [picked _ _ _ _ _ _ valid] at p
    obtain ⟨in_,actual⟩:=Bool.and_eq_true_iff.mp p
    have lower:startAt w t (st t).next ≤ i:=of_decide_eq_true in_
    by_cases last_:t=xs.length
    · subst t
      have finish : read pin j ((bridge w 0 none)[i-startAt w xs.length (st xs.length).next]?)=true:=by
        rw [root_read];simpa [signal] using actual
      obtain ⟨r,r_,v⟩:=(meaningful ..).mp finish
      exact ⟨r,(located s w i r).mpr (Or.inr ⟨_,by dsimp only [st,xs] at lower ⊢;omega,r_⟩),v⟩
    · have ht':t<xs.length:=by omega
      rw [event s w t _ pin j ht'] at actual
      obtain ⟨r,r_,v⟩:=(meaningful ..).mp actual
      exact ⟨r,(located s w i r).mpr (Or.inl ⟨t,ht',_,by dsimp only [st,xs] at lower ⊢;omega,r_⟩),v⟩
  · rintro ⟨r,r_,val⟩
    rcases (located s w i r).mp r_ with ⟨t,ht,off,pos,here⟩|⟨off,pos,here⟩
    · refine ⟨t,List.mem_range.mpr (Nat.lt_succ_of_lt ht),?_⟩
      rw [picked xs w i pin j t ht.le]
      have eq_:i-startAt w t (st t).next=off:=by change i=startAt w t (st t).next+off at pos;omega
      change (decide (startAt w t (st t).next ≤ i) && signal xs w t (i-startAt w t (st t).next) pin j)=true
      rw [eq_,event s w t off pin j ht]
      refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,(meaningful ..).mpr ⟨r,here,val⟩⟩
      change i=startAt w t (st t).next+off at pos;omega
    · refine ⟨xs.length,List.mem_range.mpr (Nat.lt_succ_self _),?_⟩
      rw [picked xs w i pin j xs.length le_rfl]
      change i=startAt w xs.length (st xs.length).next+off at pos
      have eq_:i-startAt w xs.length (st xs.length).next=off:=by omega
      change (decide (startAt w xs.length (st xs.length).next ≤ i) && signal xs w xs.length (i-startAt w xs.length (st xs.length).next) pin j)=true
      rw [eq_]
      refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
      simpa [signal,root_read] using (meaningful pin j ((bridge w 0 none)[off]?)).mpr ⟨r,here,val⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand.searched
