import Paper7.PermissionBarePortSource
import Paper7.PermissionBareRecordTable

/-! Print every real seat of the original nonreflected or positive
reflected layout as one compact table in common component order. The
only payload is the measured first-fit source; both rank arrays are
created by the same code before the table is written. -/
namespace Paper7.PermissionBareWholeFile
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Public
open PermissionBarePhysicalField PermissionBarePortNumber PermissionBarePortSource PermissionBarePortLookup
open PermissionBareVacantProgram PermissionBareRecordState PermissionBareWholeSlots PermissionBareVacantRows
open PermissionExposedFirstFit SourceSeats ExposureSeats PermissionBareSegmentAddress NativeBinary
open PermissionBareRecordTable PermissionBarePortField

def table (rev:Bool) (w:Term 7):Family 7:=PermissionBareRecordTable.program (allPorts rev) rows_ rows_ w top
def program (rev:Bool) (w:Term 7):Family 7:=.seq code (table rev w)
def length (w:Term 7):Term 7:=rows_.times w

theorem addr_lt (s:Seat (k+2) 64 b):
    addr s<4*(64^(k+2)*64^(k+2)*reserveCount k b):=by
  have h:=(DNNF.Explicit.NativeLayout.dense (64^(k+2)) (reserveCount (k+2) b) (DNNF.Explicit.NativeLayout.rawSeat _ _ s)).isLt
  change addr s<64^(k+2)*64^(k+2)*reserveCount (k+2) b at h
  rw [height_] at h;exact h.trans_eq (by ring)

theorem run_ (rev:Bool) (w:Term 7) (v:Fin 7→ℕ) (m:ℤ→Bool) (K F:ℕ) {k b:ℕ} (es:ℕ→Pair (labels k))
    (k_:count.eval v=K) (qq:bins.eval v=labels k) (rr:slots.eval v=reserveCount k b)
    {E:Type} (old:Fin K≃E) (sl:E×Bool↪Segment k 64 b) (good:∀p,Core (cell (seat (sl p) 0)))
    (unused:Fin F≃Vacant sl)
    (bank:all v (labels k) (reserveCount k b) K es m)
    (fit:∀i:Fin K,∀a,ordinal (reserveCount k b) es i.val a<reserveCount k b)
    (names:∀i:Fin K,∀a,seed (sl (old i,a))=wire (reserveCount k b) es (reserveCount k b) (i.val,a))
    (free:∀j:Fin F,vacant (reserveCount k b) K es (reserveCount k b) (seed (unused j).val)=true ∧
      PermissionExposedCompactRank.rank (vacant (reserveCount k b) K es (reserveCount k b)) (seed (unused j).val)=j.val)
    (count_:F=holeCount (reserveCount k b) K (reserveCount k b) es)
    (bits:rows_.eval v≤2^w.eval v):
    let f:=value old good unused rev
    view (rows 0 m ((table rev w).rows v)) (top.eval v) ((length w).eval v)=
      PermissionBareRecordTable.fields (w.eval v) (PermissionBarePortLookup.result f) (total K F):=by
  let S:=64^(k+2)*64^(k+2)*reserveCount k b
  have n:n₀.eval v=S:=by have h:=(sizes v).2.1;rw [qq,rr,←DNNF.Explicit.NativeLayout.full_count] at h;exact h
  have actual:F+2*K=S:=by
    rw [count_];apply (capacity_ (reserveCount k b) K (reserveCount k b) es le_rfl fit).trans
    unfold S arraySize span;rw [←DNNF.Explicit.NativeLayout.full_count];unfold DNNF.Explicit.NativeLayout.width_;ring
  have total_:total K F=4*S:=by unfold PermissionBarePortNumber.total;omega
  have countF:regularCount.eval v=F:=by
    change n₀.eval v-((Term.constant 2).times count).eval v=F;rw [Term.times_value,n,k_];change S-2*K=F;omega
  have T:rows_.eval v=total K F:=by rw [rows_,Term.times_value,n,total_];rfl
  let f:=value old good unused rev
  have room (i:ℕ) (bound:i<rows_.eval v):PermissionBarePortLookup.result f i<rows_.eval v:=by
    have live:i<total K F:=bound.trans_eq T;rw [PermissionBarePortLookup.result,dif_pos live];exact (addr_lt _).trans_eq (T.trans total_).symm
  have exact_:=checked_ (allPorts rev) rows_ rows_ w top v m (PermissionBarePortLookup.result f) room
    (fun i hi=>(room i hi).trans_le bits) (fun i hi y _=>located rev v m (top.eval v) K F i y f k_ countF
      (hi.trans_eq T) (indexed rev v m K es k_ qq rr old sl good unused bank fit names free))
  let tape:=PermissionBareRecordTable.fields (w.eval v) (PermissionBarePortLookup.result f)
  have nbits:(tape (rows_.eval v)).length=(length w).eval v:=by rw [show (tape (rows_.eval v)).length=rows_.eval v*w.eval v from field_count ..,length,Term.times_value]
  let out:=rows 0 m ((table rev w).rows v)
  exact (congrArg (view out (top.eval v)) nbits.symm).trans (exact_.1.trans (congrArg tape T))

end Paper7.PermissionBareWholeFile
#print axioms Paper7.PermissionBareWholeFile.run_
