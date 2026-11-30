import Paper7.QuantumKernelInternalValues
import Paper7.QuantumKernelTerminalPacket

/-! Split an original local row at the exact boundary between the
three entries per two-wire stage and the final wire entries. -/
noncomputable section
namespace Paper7.QuantumKernelRow
open QuantumGates QuantumCyclotomic QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumDoubled QuantumLocalArchive
open QuantumKernelRequest QuantumKernelLayout QuantumKernelBits QuantumKernelPacked QuantumKernelPacket
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField
def limit (P:Params k):=(Term.constant 3).times (P 2)
def plan (both left bra:Bool) (P:Params k) (row:Term k):Plan k:=
  let j:=row.minus (limit P)
  switch (.pure_ (less row (limit P))) (QuantumKernelInternal.plan P left bra row)
    (if left then QuantumKernelInternal.unit_ P bra else
      if both then QuantumKernelTerminalPacket.plan P j bra else QuantumKernelTerminalPacket.raw P j bra)
theorem limit_ (q:Query b) (P:Params k) (v:Fin k→ℕ) (valid:Valid q P v):(limit P).eval v=3*stages q.i.gs:=by
  rw [limit,Term.times_value,valid 2];rfl
theorem early_ (q:Query b) (P:Params k) (row:Term k) (v:Fin k→ℕ) (valid:Valid q P v):
    (Rel.pure_ (less row (limit P))).holds v q.m q.medium.length↔row.eval v<3*stages q.i.gs:=by
  change (less row (limit P)).holds v↔_;rw [less_,limit_ q P v valid]
theorem end_index (gs:List (Gate n)) (x z:Basis n) (j:Fin n):(QuantumTerminal.index gs x z j).val=3*stages gs+j.val:=by
  change (prepare gs 0 (start x)).1.length+j.val=_;rw [prepare_length]
theorem last_index (gs:List (Gate n)) (x z:Basis n) (a:Row gs x z) (last_:3*stages gs≤a.val):
    ∃j:Fin n,a=QuantumTerminal.index gs x z j:=by
  have cap:a.val<3*stages gs+n:=a.isLt.trans_eq (QuantumRawEdgeRows.count_ gs x z)
  let j:Fin n:=⟨a.val-3*stages gs,by omega⟩
  exact ⟨j,Fin.ext (by rw [end_index];change a.val=3*stages gs+(a.val-3*stages gs);omega)⟩
theorem usual (q:Query b) (left bra:Bool) (yes:bra=true→b=true) (fixed:b=false∨left=true)
    (P:Params k) (row:Term k) (v:Fin k→ℕ) (U:ℕ) (valid:Valid q P v) (a:Row q.i.gs q.i.x q.i.z)
    (loc:row.eval v=a.val) (len:length q.i<U) (wires:q.i.n<U) (fee:QuantumMatrixPass.width (length q.i)≤U):
    text_ U q.m q.medium.length (plan b left bra P row) v=
      (normal (QuantumMatrixPass.width (length q.i)) bra (halfValue left (list_ q.i.gs q.i.x q.i.z)[a.val] (q.layer bra))).packet:=by
  rw [plan,switch_,early_ q P row v valid,loc]
  by_cases h:a.val<3*stages q.i.gs
  · rw [if_pos h];exact QuantumKernelInternal.internal q P left bra yes row v U valid a loc h len wires fee
  · rw [if_neg h];obtain ⟨j,rfl⟩:=last_index _ _ _ a (by omega)
    have id_:(row.minus (limit P)).eval v=j.val:=by change row.eval v-(limit P).eval v=j.val;rw [loc,limit_ q P v valid,end_index];omega
    rw [QuantumTerminal.final_tensor];cases left with
    | true=>
      rw [if_pos rfl];have w:=QuantumKernelTerminalPacket.width_ q P v valid
      simpa only [w,halfValue] using QuantumKernelInternal.unit_value P bra v q.m q.medium.length U (w.symm ▸ fee)
    | false=>
      have amp:b=false:=fixed.resolve_right (by decide)
      rw [if_neg (by decide),if_neg (by simp [amp])]
      exact QuantumKernelTerminalPacket.plain_value q P _ bra yes v U valid j id_ fee
def rightData (q:Query true) (a:Segment q.i.gs q.i.x q.i.z):Data:=
  let w:=QuantumMatrixPass.width (length q.i)
  match QuantumTerminal.split_ q.i.gs q.i.x q.i.z a.1 with
  | .inl j=>normal w a.2 (halfValue false (prepared q.i.gs q.i.x).1[j.val] (q.layer a.2))
  | .inr i=>QuantumKernelTerminalPacket.D q a.2 i
theorem right_meaning (q:Query true) (a:Segment q.i.gs q.i.x q.i.z):
    (rightData q a).value=rightWord q.i.gs q.i.x q.i.z q.i.J a (q.vector∘edgeId q.i.gs q.i.J):=by
  cases eq:QuantumTerminal.split_ q.i.gs q.i.x q.i.z a.1 with
  | inl j=>simp only [rightData,rightWord,eq,value_normal,QuantumKernelRequest.doubled]
  | inr j=>simp only [rightData,rightWord,eq,QuantumKernelTerminalPacket.meaning]
theorem right (q:Query true) (side:q.isLeft=false) (bra:Bool) (P:Params k) (row:Term k) (v:Fin k→ℕ) (U:ℕ)
    (valid:Valid q P v) (a:Row q.i.gs q.i.x q.i.z) (loc:row.eval v=a.val)
    (at_:q.localID true=(rightId q.i.gs q.i.x q.i.z (a,bra)).val)
    (len:length q.i<U) (wires:q.i.n<U) (fee:QuantumMatrixPass.width (length q.i)≤U):
    text_ U q.m q.medium.length (plan true false bra P row) v=(rightData q (a,bra)).packet:=by
  let eq_:=QuantumTerminal.split_ q.i.gs q.i.x q.i.z
  obtain ⟨j,rfl⟩:=eq_.symm.surjective a
  cases j with
  | inl j=>
    have small:j.val<3*stages q.i.gs:=by have h:=j.isLt;change j.val<(prepare q.i.gs 0 (start q.i.x)).1.length at h;rwa [prepare_length] at h
    have actual:eq_.symm (.inl j)=QuantumTerminal.earlier q.i.gs q.i.x q.i.z j:=QuantumTerminal.first ..
    have pos:row.eval v=j.val:=loc.trans (congrArg Fin.val actual)
    rw [plan,switch_,early_ q P row v valid,if_pos (pos ▸ small),rightData,show eq_ (eq_.symm (.inl j))=.inl j from eq_.apply_symm_apply _]
    have found:=QuantumKernelInternal.internal q P false bra (fun _=>rfl) row v U valid _ loc (by simpa only [actual,QuantumTerminal.earlier] using small) len wires fee
    simpa only [actual,QuantumTerminal.earlier_tensor] using found
  | inr i=>
    have actual:eq_.symm (.inr i)=QuantumTerminal.index q.i.gs q.i.x q.i.z i:=QuantumTerminal.last ..
    have pos:row.eval v=3*stages q.i.gs+i.val:=loc.trans ((congrArg Fin.val actual).trans (end_index ..))
    have late:¬row.eval v<3*stages q.i.gs:=by omega
    have id_:(row.minus (limit P)).eval v=i.val:=by change row.eval v-(limit P).eval v=i.val;rw [pos,limit_ q P v valid];omega
    rw [plan,switch_,early_ q P row v valid,if_neg late,if_neg (by decide),if_pos rfl,rightData,show eq_ (eq_.symm (.inr i))=.inr i from eq_.apply_symm_apply _]
    exact QuantumKernelTerminalPacket.read q side P _ bra v U valid i id_ (actual ▸ at_) fee
#print axioms right
end Paper7.QuantumKernelRow
end
