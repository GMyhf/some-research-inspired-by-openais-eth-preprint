import Paper7.QuantumEndpointChoiceScan

/-! The source-stage rank and a genuine wire mark select one original
time and one original wire, including intervening one-wire dates. -/
noncomputable section
namespace Paper7.QuantumKernelDates
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumEndpointFile QuantumIncidenceBank QuantumEndpointScan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField NativePhysicalSlots.Stream
theorem monotone (gs:List (Gate n)) {i j:ℕ} (within:i≤j):stages (gs.take i)≤stages (gs.take j):=by
  obtain ⟨extra,eq⟩:=List.take_prefix_take_left (l:=gs) within
  rw [←eq,stages_append];omega
theorem increases (gs:List (Gate n)) (t:ℕ) (i:Fin n) (s:Bool) (hit:mark gs t s i.val=true):
    stages (gs.take t)+1=stages (gs.take (t+1)):=by
  obtain ⟨p,v,a,b,h,g,shape,time_,_⟩:=event_of_mark gs t s i hit
  rw [←time_,shape];change stages ((p++Gate.double a b h g::v).take p.length)+1=_
  rw [List.take_left,show p.length+1=(p++[Gate.double a b h g]).length by simp,
    show record p v a b h g=(p++[Gate.double a b h g])++v by simp [record],List.take_left,stages_append]
  rfl
theorem marked_unique (gs:List (Gate n)) (t u:ℕ) (i j:Fin n) (s:Bool)
    (first:mark gs t s i.val=true) (second:mark gs u s j.val=true) (same:stages (gs.take t)=stages (gs.take u)):t=u ∧ i=j:=by
  have eq:t=u:=by
    by_cases lt:t<u
    · have l:stages (gs.take (t+1))≤stages (gs.take u):=monotone gs (by omega);have h:=increases gs t i s first;omega
    by_cases gt:u<t
    · have l:stages (gs.take (u+1))≤stages (gs.take t):=monotone gs (by omega);have h:=increases gs u j s second;omega
    omega
  subst u
  refine ⟨rfl,?_⟩
  obtain ⟨p,v,a,b,h,g,shape,d,w⟩:=event_of_mark gs t s i first
  rw [←d,shape,show record p v a b h g=p++Gate.double a b h g::v from rfl,
      at_event,touched,decide_eq_true_eq] at second
  rw [←w];apply Fin.ext;cases s <;>simpa only [name,Bool.false_eq_true,↓reduceIte] using second.symm
def date (L N r t:Term k) (s:Bool):Rel k:=.and (lt_ t L) (.and (rank L t r) (.ex N (markP L.up t.up index s)))
def wire_ (L N t i:Term k) (s:Bool):Rel k:=.and (lt_ i N) (markP L t i s)
theorem when_ (gs:List (Gate n)) (l N r t:Term k) (s:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (data_:Ready gs (l.eval v) C m) (n_:N.eval v=n) (r_:r.eval v≤l.eval v)
    (d:ℕ) (i:Fin n) (hit:mark gs d s i.val=true) (rank_:r.eval v=stages (gs.take d)):
    (date l N r t s).holds v m C↔t.eval v=d:=by
  let now:=t.eval v;let L:=l.eval v
  have dd:d<L:=(active_lt _ _ _ ⟨s,hit⟩).trans_le data_.count
  change ((less t l).holds v ∧ (rank l t r).holds v m C ∧ ∃j<N.eval v,(markP l.up t.up index s).holds (extend v j) m C)↔_
  rw [less_,n_]
  have terms (j:Fin n) (good:now<L):
      (markP l.up t.up index s).holds (extend v j.val) m C↔mark gs now s j.val=true:=by
    have res:=mark_ok l.up t.up index s (extend v j.val) m C (by rw [Term.lifted];exact data_) (by rwa [Term.lifted,Term.lifted]) j (index_value ..)
    simpa only [Term.lifted] using res
  constructor
  · rintro ⟨good,rnk,j,jlt,found⟩;let J:Fin n:=⟨j,jlt⟩
    have h:mark gs now s J.val=true:=(terms J good).mp found
    have val_:=(rank_ok l t r v m C data_ good.le r_).mp rnk
    exact (marked_unique gs now d J i s h hit (val_.symm.trans rank_)).1
  · intro eq;change now=d at eq;have good:now<L:=eq.symm ▸ dd
    refine ⟨good,(rank_ok l t r v m C data_ good.le r_).mpr (by change _=stages (gs.take now);rw [eq];exact rank_),i.val,i.isLt,(terms i good).mpr ?_⟩
    exact eq.symm ▸ hit
theorem wire_eq (gs:List (Gate n)) (L N t j:Term k) (s:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (data_:Ready gs (L.eval v) C m) (n_:N.eval v=n) (i:Fin n) (hit:mark gs (t.eval v) s i.val=true):
    (wire_ L N t j s).holds v m C↔j.eval v=i.val:=by
  have d: t.eval v<L.eval v:=(active_lt _ _ _ ⟨s,hit⟩).trans_le data_.count
  change ((less j N).holds v ∧ _)↔_;rw [less_,n_]
  constructor
  · rintro ⟨valid,found⟩;let w:Fin n:=⟨j.eval v,valid⟩
    have other:mark gs (t.eval v) s w.val=true:=(mark_ok L t j s v m C data_ d w rfl).mp found
    exact congrArg Fin.val (marked_unique gs _ _ w i s other hit rfl).2
  · intro e;exact ⟨e.symm ▸ i.isLt,(mark_ok L t j s v m C data_ d i e).mpr hit⟩
#print axioms marked_unique
#print axioms when_
end Paper7.QuantumKernelDates
end
