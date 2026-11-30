import Paper7.QuantumKernelDates
import Paper7.QuantumKernelLayout

/-! A queried stage has exactly one originating two-wire gate.
The date and wire arguments to the subsequent scan are bound by the
printed incidence data, with no date supplied in the D1 request. -/
noncomputable section
namespace Paper7.QuantumKernelChronology
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumEndpointFile QuantumIncidenceBank QuantumKernelDates QuantumKernelRequest QuantumKernelLayout QuantumLocalArchive
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
structure Event (gs:List (Gate n)) (r:ℕ) where
  firstPart:List (Gate n)
  lastPart:List (Gate n)
  a:Fin n
  b:Fin n
  dis:a≠b
  op:Double
  shape:gs=record firstPart lastPart a b dis op
  rank_:stages firstPart=r
theorem exists_event (gs:List (Gate n)) (r:ℕ) (valid:r<stages gs):Nonempty (Event gs r):=by
  obtain ⟨p,t,a,b,h,g,eq,s⟩:=by_rank gs r valid;exact ⟨⟨p,t,a,b,h,g,eq,s⟩⟩
def Event.d (e:Event gs r):Fin gs.length:=⟨e.firstPart.length,by
  have h:=congrArg List.length e.shape;rw [record,List.length_append,List.length_cons] at h;omega⟩
def Event.u {gs:List (Gate n)} (e:Event gs r) (s:Bool):Fin n:=name s e.a e.b
theorem Event.hit (e:Event gs r):gs[e.d.val]?=some (.double e.a e.b e.dis e.op):=by
  apply (congrArg (fun ys:List _=>ys[e.firstPart.length]?) e.shape).trans;rw [record,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
theorem Event.pre (e:Event gs r):gs.take e.d.val=e.firstPart:=by
  apply (congrArg (fun ys:List _=>ys.take e.firstPart.length) e.shape).trans;exact List.take_left
theorem Event.marked (e:Event gs r) (s:Bool):mark gs e.d.val s (e.u s).val=true:=by
  rw [mark_some gs e.d.val _ s (e.u s) e.hit];cases s <;>simp [Event.u,name,touched]
def scanDate (P:Params k) (r:Term k) (s:Bool) (body:Plan (k+1)):Plan k:=
  select_ (date (P 0).up (P 1).up r.up index s) body
def scanWire (P:Params k) (t:Term k) (s:Bool) (body:Plan (k+1)):Plan k:=
  select_ (wire_ (P 0).up (P 1).up t.up index s) body
theorem selectedDate (q:Query b) (P:Params k) (r:Term k) (s:Bool) (p:Plan (k+1)) (v:Fin k→ℕ) (U:ℕ)
    (valid:Valid q P v) (e:Event q.i.gs (r.eval v)) (fee:length q.i<U):
    text_ U q.m q.medium.length (scanDate P r s p) v=text_ U q.m q.medium.length p (extend v e.d.val):=by
  let L:=length q.i
  have stage_:stages (q.i.gs.take e.d.val)=r.eval v:=by rw [e.pre,e.rank_]
  have dg:e.d.val< L:=e.d.isLt.trans_le (ready q).count
  apply selected_ _ _ _ _ _ _ _ (dg.trans fee);intro j _
  let z:=extend v j
  have l:(P 0).up.eval z=L:=(Term.lifted ..).trans (valid 0)
  have r_:r.up.eval z=r.eval v:=Term.lifted ..
  have cap:r.eval v≤L:=by rw [←stage_];exact (QuantumEndpointScan.stages_le _).trans (List.length_take_le .. |>.trans dg.le)
  have found:=when_ q.i.gs (P 0).up (P 1).up r.up index s z q.m q.medium.length (l.symm ▸ ready q)
    ((Term.lifted ..).trans (valid 1)) (by rw [l,r_];exact cap) e.d.val (e.u s) (e.marked s) (r_.trans stage_.symm)
  simpa only [z,index_value] using found
theorem selectedWire (q:Query b) (P:Params k) (t:Term k) (s:Bool) (p:Plan (k+1)) (v:Fin k→ℕ) (U:ℕ)
    (valid:Valid q P v) {r:ℕ} (e:Event q.i.gs r) (time_:t.eval v=e.d.val) (fee:q.i.n<U):
    text_ U q.m q.medium.length (scanWire P t s p) v=text_ U q.m q.medium.length p (extend v (e.u s).val):=by
  apply selected_ _ _ _ _ _ _ _ ((e.u s).isLt.trans fee);intro j _
  let z:=extend v j
  have l:(P 0).up.eval z=length q.i:=(Term.lifted ..).trans (valid 0)
  have date_:t.up.eval z=e.d.val:=(Term.lifted ..).trans time_
  have found:=wire_eq q.i.gs (P 0).up (P 1).up t.up index s z q.m q.medium.length (l.symm ▸ ready q)
    ((Term.lifted ..).trans (valid 1)) (e.u s) (date_.symm ▸ e.marked s)
  simpa only [z,index_value] using found
#print axioms selectedDate
#print axioms selectedWire
end Paper7.QuantumKernelChronology
end
