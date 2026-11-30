import Paper7.RegionDeploymentPredecessors
/-! The physical counter, end-of-record test and complete finite region list
generate precisely the topologically ordered sequence of genuine solves. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment
open NativeDfsControl.Files NativeDfsLeaf
namespace Source

def item (x:Source) (f:x.Values) (t:ℕ):Row:=
  let v:=x.vertex t;let r:=x.region v
  ⟨x.limit,x.original,v,r,x.rows.drop (v+1),MaskFile.mask r.ports (x.cursor t),x.earlier f t⟩
def visit (x:Source) (f:x.Values) (t:ℕ) (active:t<x.total):Cursor:=
  ⟨x.item f t,x.cursor t,(x.position t).2,rfl,(x.current_live active).trans (x.all_count.trans_lt Nat.lt_two_pow_self),
    x.port_limit _,(f (x.vertex t) (x.cursor t)).file⟩
def state (x:Source) (f:x.Values) (t:ℕ):Word:=if t<x.total then (x.item f t).state else bank (x.earlier f x.total)

theorem initialized (x:Source):x.vertex 0=0 ∧ x.cursor 0=0:=by
  have head_:x.vertex 0=0:=x.locate (Nat.zero_le 0) (x.strict_offset (Nat.zero_lt_succ 0))
  rw [cursor,head_];exact ⟨rfl,rfl⟩

theorem region_at (x:Source) {v:ℕ} (active:v<x.rows.length):x.rows.drop v=x.region v::x.rows.drop (v+1):=by
  rw [List.drop_eq_getElem_cons active];change x.rows[v]::_=x.rows[v]?.getD fallback::_;simp [active]

theorem current_written (x:Source) (f:x.Values) (t:ℕ) (ht:t<x.total):
    (x.visit f t ht).written=x.earlier f (t+1):=by
  rw [append_slot]
  have k:(x.visit f t ht).key=x.keyAt (x.vertex t) (x.cursor t):=by
    unfold Cursor.key keyAt;congr
    exact (x.named (x.current_live ht) (x.cursor t)).symm
  let before:=x.earlier f t
  let val:Word:=(f (x.vertex t) (x.cursor t)).file
  exact congrArg (fun key:Key x.limit=>before++[(key,val)]) k

theorem next_same (x:Source) (f:x.Values) {t:ℕ} (ht:t<x.total) (inside:x.cursor t+1<x.entries (x.vertex t)):
    (x.visit f t ht).more.state=(x.item f (t+1)).state:=by
  obtain ⟨v,j⟩:=x.same_next inside
  have eq:=x.current_written f t ht
  change (Row.mk x.limit x.original (x.vertex t) (x.region (x.vertex t)) (x.rows.drop (x.vertex t+1))
    (MaskFile.mask (x.region (x.vertex t)).ports (x.cursor t+1)) (x.visit f t ht).written).state=_
  rw [eq];unfold item;rw [v,j]

theorem next_area (x:Source) (f:x.Values) {t:ℕ} (ht:t<x.total) (inside:t+1<x.total) (end_:x.cursor t+1=x.entries (x.vertex t)):
    (x.visit f t ht).other.state=(x.item f (t+1)).state:=by
  obtain ⟨v,j⟩:=x.later_next end_
  have more:x.vertex t+1<x.rows.length:=v ▸ x.current_live inside
  have split:=x.region_at more
  have eq:=x.current_written f t ht
  change (Row.mk x.limit x.original (x.vertex t+1) (head_ (x.rows.drop (x.vertex t+1))) (rest_ (x.rows.drop (x.vertex t+1)))
    (MaskFile.mask (head_ (x.rows.drop (x.vertex t+1))).ports 0) (x.visit f t ht).written).state=_
  rw [eq,split];unfold item;rw [v,j];rfl

theorem carried (x:Source) (f:x.Values) {t:ℕ} (ht:t<x.total):
    (x.visit f t ht).result=decide (t+1=x.total)::x.state f (t+1):=by
  let c:=x.visit f t ht
  have mark:c.carry=decide (x.cursor t+1=x.entries (x.vertex t)):=rfl
  rw [Cursor.result,mark]
  by_cases last_:x.cursor t+1=x.entries (x.vertex t)
  · rw [decide_eq_true last_,if_pos rfl,Cursor.after]
    by_cases final_:t+1=x.total
    · have V:x.vertex t+1=x.rows.length:=by
        apply x.strict_offset.injective
        have k:=(x.position t).1
        change x.offset (x.vertex t)+x.entries (x.vertex t)=x.offset x.rows.length
        change t+1=x.offset x.rows.length at final_;omega
      have zero:c.row.later=[]:=by change x.rows.drop (x.vertex t+1)=[];rw [V,List.drop_length]
      have flag:(tailFile c.row.later).length=0:=(empty_iff _).mpr zero
      rw [if_pos flag,decide_eq_true final_,state,if_neg (by omega),←final_,←x.current_written f t ht]
    · have nt:t+1<x.total:=by omega
      have bound:=x.current_live nt
      have v:=(x.later_next last_).1
      have rem:x.vertex t+1<x.rows.length:=by omega
      have ne:(tailFile c.row.later).length≠0:=by
        intro h;have nil: x.rows.drop (x.vertex t+1)=[]:=(empty_iff _).mp h
        rw [x.region_at rem] at nil;exact List.cons_ne_nil _ _ nil
      rw [if_neg ne,decide_eq_false final_,state,if_pos nt,x.next_area f ht nt last_]
  · have inside:x.cursor t+1<x.entries (x.vertex t):=by have:= (x.position t).2;omega
    have nt:t+1<x.total:=by
      have v:=(x.same_next inside).1
      have now:=x.current_live ht
      exact (x.between (t+1)).2.trans_le (x.strict_offset.monotone (by rw [v];exact now))
    rw [decide_eq_false last_,if_neg Bool.false_ne_true,decide_eq_false (Nat.ne_of_lt nt),state,if_pos nt,x.next_same f ht inside]

end Source
end Paper7.RegionHierarchy.Deployment
#print axioms Paper7.RegionHierarchy.Deployment.Source.carried
