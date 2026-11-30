import Paper7.QuantumEndpointCriterion

/-! A segment's incoming spin is either its specified source wire bit
or the output port of the last earlier two-wire gate on that wire.
All date and port tests refer to the original chronology. -/
noncomputable section
namespace Paper7.QuantumLocalPrevious
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumEndpointFile QuantumIncidenceBank
open scoped Classical
theorem taken (gs:List (Gate n)) (t d:ℕ) (s:Bool) (i:Fin n) (dt:d<t):
    mark (gs.take t) d s i.val=mark gs d s i.val:=by
  by_cases h:d<gs.length
  · simp only [mark,List.length_take,lt_min_iff,dt,h,and_self,dif_pos,List.getElem_take]
  · simp only [mark,List.length_take,lt_min_iff,dt,h,and_false,dif_neg,not_false_eq_true]
theorem taken_live (gs:List (Gate n)) (t d:ℕ) (i:Fin n) (dt:d<t):
    active (gs.take t) d i↔active gs d i:=by simp only [active,taken _ _ _ _ _ dt]
theorem earlier (gs:List (Gate n)) (t:ℕ) (i:Fin n):
    i∈support (gs.take t)↔∃d<t,active gs d i:=by
  rw [support_iff];constructor
  · rintro ⟨k,s,h⟩;have dt:k.val<t:=k.isLt.trans_le (List.length_take_le ..)
    exact ⟨k.val,dt,(taken_live gs t _ i dt).mp ⟨s,by rw [mark,dif_pos k.isLt];exact h⟩⟩
  · rintro ⟨d,dt,on_⟩;have h: d<(gs.take t).length:=active_lt _ _ _ ((taken_live gs t d i dt).mpr on_)
    obtain ⟨s,ok⟩:=(taken_live gs t d i dt).mpr on_;exact ⟨⟨d,h⟩,s,by simpa only [mark,dif_pos h] using ok⟩
def Latest (gs:List (Gate n)) (t:ℕ) (i:Fin n) (d:ℕ) (s:Bool):Prop:=
  d<t ∧ mark gs d s i.val=true ∧ ∀j,d<j→j<t→¬active gs j i
theorem last (gs:List (Gate n)) (t:ℕ) (i:Fin n) (live:∃d<t,active gs d i):
    ∃d s,Latest gs t i d s:=by
  classical
  let F:Finset ℕ:=(Finset.range t).filter (fun j=>active gs j i)
  obtain ⟨a,at_,on_⟩:=live
  have h:F.Nonempty:=⟨a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr at_,on_⟩⟩
  let d:=F.max' h
  obtain ⟨inside,active_⟩:=Finset.mem_filter.mp (F.max'_mem h);obtain ⟨s,sig⟩:=active_
  exact ⟨d,s,Finset.mem_range.mp inside,sig,fun j dj jt on_=>dj.not_ge (Finset.le_max' F j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr jt,on_⟩))⟩
theorem end_ (gs:List (Gate n)) (x:Basis n) (t:ℕ) (i:Fin n) (d:ℕ) (s:Bool) (given:Latest gs t i d s):
    (prepared (gs.take t) x).2.start i=.port (port_ (stages (gs.take d)) s true):=by
  let pre:=gs.take t
  obtain ⟨dt,m,none⟩:=given
  have on_:mark pre d s i.val=true:=(taken gs t d s i dt).trans m
  obtain ⟨p,q,a,b,dis,g,split_,size,wire⟩:=event_of_mark pre d s i on_
  let gate:=Gate.double a b dis g;let start:=p++[gate]
  have startLen:start.length=d+1:=by simp [start,size]
  have form:pre=start++q++[]:=by simp only [split_,record,start,gate,List.append_nil,List.append_assoc,List.singleton_append]
  have no:i∉support q:=by
    apply (quiet_dates start q [] i).mpr;intro j lo hi act_
    have jl: j<pre.length:=by rw [form,List.append_nil,List.length_append];exact hi
    have jt:j<t:=jl.trans_le (List.length_take_le ..)
    have livePre:active pre j i:=by rw [form];exact act_
    exact none j (by omega) jt ((taken_live gs t j i jt).mp livePre)
  have at_:pre.take d=p:=by rw [←size,split_,record,List.take_left]
  have small:gs.take d=p:=by simpa only [pre,List.take_take,Nat.min_eq_left dt.le] using at_
  rw [small,show gs.take t=record p q a b dis g from split_,←wire]
  exact hanging p q x a b dis g s (wire ▸ no)
def read (gs:List (Gate n)) (x:Basis n) (t:ℕ) (i:Fin n) (bits:ℕ→Bool):Prop:=
  ((¬∃d<t,active gs d i) ∧ x i=true) ∨ ∃d s,Latest gs t i d s ∧ bits (port_ (stages (gs.take d)) s true)=true
theorem actual (gs:List (Gate n)) (x:Basis n) (t:ℕ) (i:Fin n) (bits:ℕ→Bool):
    read gs x t i bits ↔ ((prepared (gs.take t) x).2.start i).read bits=true:=by
  by_cases live:∃d<t,active gs d i
  · obtain ⟨d,s,given⟩:=last gs t i live
    constructor
    · rintro (⟨no,_⟩|⟨k,a,on_,yes⟩)
      · exact False.elim (no live)
      · rw [end_ gs x t i k a on_];exact yes
    · intro h;exact Or.inr ⟨d,s,given,by rwa [end_ gs x t i d s given] at h⟩
  · have empty:i∉support (gs.take t):=fun yes=>live ((earlier gs t i).mp yes)
    have boundary:(prepared (gs.take t) x).2.start i=.boundary (x i):=quiet _ _ _ _ empty
    rw [boundary];change ((¬_∧_)∨_)↔x i=true
    constructor
    · rintro (⟨_,b⟩|⟨d,s,given,_⟩)
      · exact b
      · exact False.elim (live ⟨d,given.1,s,given.2.1⟩)
    · exact fun yes=>Or.inl ⟨live,yes⟩
#print axioms actual
end Paper7.QuantumLocalPrevious
end
