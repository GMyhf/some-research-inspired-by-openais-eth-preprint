import Paper7.NormalBarrierSparseStreamCost
/-! The list in this module specifies the visit order. The actual
successor descends one current word and need not construct this list. -/
namespace Paper7.NormalBarrier.LowWeight
open CapacityPatternsFinite

def states:ℕ→ℕ→List (List Bool)
  | 0,_=>[[]]
  | w+1,0=>[List.replicate (w+1) false]
  | w+1,d+1=>(states w (d+1)).map (false::·)++(states w d).map (true::·)

def successor:ℕ→List Bool→Option (List Bool)
  | _,[]=>none
  | 0,_::_=>none
  | d+1,false::bs=>some (match successor (d+1) bs with|some r=>false::r|none=>true::List.replicate bs.length false)
  | d+1,true::bs=>(successor d bs).map (true::·)

theorem start (w d:ℕ):(states w d)[0]?=some (List.replicate w false):=by
  induction w generalizing d with
  | zero=>rfl
  | succ w ih=>cases d with
    | zero=>simp [states]
    | succ d=>
      have h:=ih (d+1)
      have pos:0<(states w (d+1)).length:=(List.getElem?_eq_some_iff.mp h).choose
      rw [states,List.getElem?_append_left (by simpa using pos),List.getElem?_map,h];rfl

theorem width (w d:ℕ) (bs:List Bool) (h:bs∈states w d):bs.length=w:=by
  induction w generalizing d bs with
  | zero=>simpa [states] using h
  | succ w ih=>cases d with
    | zero=>simp [states] at h;rw [h,List.length_replicate]
    | succ d=>rcases List.mem_append.mp h with l|r <;>obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ‹_› <;>simp [ih _ _ hx]

theorem visits_aux (ids:List V) [DecidableEq V] (d:ℕ):
    (states ids.length d).length=(SparseRecognition.small ids d).length:=by
  induction ids generalizing d with
  | nil=>simp [states,SparseRecognition.small]
  | cons x xs ih=>cases d <;>simp [states,SparseRecognition.small,ih]
theorem visits (w d:ℕ):(states w d).length=volume w d:=by
  have h:=visits_aux (List.finRange w) d
  simpa only [List.length_finRange,SparseRecognition.small_length] using h

theorem positive (w d:ℕ):0<(states w d).length:=by
  have h:=start w d;exact (List.getElem?_eq_some_iff.mp h).choose

theorem follows (w d:ℕ) (i:ℕ) (h:i<(states w d).length):
    successor d (states w d)[i]=(states w d)[i+1]?:=by
  induction w generalizing d i with
  | zero=>simp [states] at h;subst i;cases d <;>rfl
  | succ w ih=>cases d with
    | zero=>simp [states] at h;subst i;rfl
    | succ d=>
      let A:=states w (d+1);let B:=states w d
      change i<((A.map (false::·))++(B.map (true::·))).length at h
      change successor (d+1) ((A.map (false::·))++(B.map (true::·)))[i]=((A.map (false::·))++(B.map (true::·)))[i+1]?
      by_cases l:i<A.length
      · rw [List.getElem_append_left (by simpa using l),List.getElem_map,successor,ih (d+1) i l]
        by_cases has:i+1<A.length
        · rw [List.getElem?_append_left (by simpa using has),List.getElem?_map,List.getElem?_eq_getElem has];rfl
        · have end_:i+1=A.length:=by omega
          have endBound : A.length ≤ i + 1 := by omega
          have right : ((A.map (false::·))++(B.map (true::·)))[i+1]?=some (true::List.replicate w false) := by
            rw [List.getElem?_append_right (by simpa using endBound),List.length_map,end_,Nat.sub_self,List.getElem?_map]
            change (states w d)[0]?.map (true::·)=_
            rw [start]
            rfl
          rw [List.getElem?_eq_none endBound,right]
          simp only [width w (d+1) A[i] (List.getElem_mem ..)]
      · have a : A.length ≤ i := Nat.le_of_not_gt l
        have cap : i - A.length < B.length := by simp only [List.length_append,List.length_map] at h;omega
        have entry : ((A.map (false::·))++(B.map (true::·)))[i]=true::B[i-A.length] := by
          have right : (A.map (false::·)).length ≤ i := by simpa using a
          rw [List.getElem_append_right right,List.getElem_map]
          congr 1; simp only [List.length_map]
        have after_ : ((A.map (false::·))++(B.map (true::·)))[i+1]?=B[i-A.length+1]?.map (true::·) := by
          rw [List.getElem?_append_right (by simpa using (Nat.le_succ_of_le a)),List.length_map,List.getElem?_map,
            show i + 1 - A.length = i - A.length + 1 by omega]
        rw [entry,after_,successor,ih d (i-A.length) cap]

end Paper7.NormalBarrier.LowWeight
#print axioms Paper7.NormalBarrier.LowWeight.visits
#print axioms Paper7.NormalBarrier.LowWeight.follows

