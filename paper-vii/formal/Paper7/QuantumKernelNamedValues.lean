import Paper7.QuantumKernelDispatch

/-! Each dense native vertex returns the correct local packet on its
actual source spins, before and after the ket/bra arithmetic. -/
noncomputable section
namespace Paper7.QuantumKernelDispatch
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumDoubled QuantumLocalArchive
open QuantumKernelRequest QuantumKernelLayout QuantumKernelPacked QuantumKernelPacket QuantumKernelRow
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField
def leftData (q:Query true) (a:Vertex q.i.gs q.i.x q.i.z q.i.J):Data:=
  let w:=QuantumMatrixPass.width (length q.i)
  match a with
  | .inl (j,bra)=>normal w bra (halfValue true (list_ q.i.gs q.i.x q.i.z)[j.val] (q.layer bra))
  | .inr i=>normal w false (leftWord q.i.gs q.i.x q.i.z q.i.J (.inr i) (q.vector∘edgeId q.i.gs q.i.J))
theorem left_meaning (q:Query true) (a:Vertex q.i.gs q.i.x q.i.z q.i.J):
    (leftData q a).value=leftWord q.i.gs q.i.x q.i.z q.i.J a (q.vector∘edgeId q.i.gs q.i.J):=by
  rcases a with ⟨a,b⟩|i
  · simp only [leftData,leftWord,value_normal,QuantumKernelRequest.doubled]
  · rfl
theorem double_size (q:Query s) (P:Params k) (v:Fin k→ℕ) (valid:Valid q P v):
    (twiceV P).eval v=(list_ q.i.gs q.i.x q.i.z).length+(list_ q.i.gs q.i.x q.i.z).length:=by
  change (V0 P).eval v+(V0 P).eval v=_;rw [V0_ q P v valid]
theorem left_call (q:Query true) (P:Params k) (row:Term k) (v:Fin k→ℕ) (U:ℕ) (valid:Valid q P v)
    (i:Vertex q.i.gs q.i.x q.i.z q.i.J) (where_:row.eval v=(leftId q.i.gs q.i.x q.i.z q.i.J i).val)
    (len:length q.i<U) (wires:q.i.n<U) (fee:QuantumMatrixPass.width (length q.i)≤U):
    text_ U q.m q.medium.length (call true true P row) v=(leftData q i).packet:=by
  rw [call,if_pos rfl,if_pos rfl,switch_,show (Rel.pure_ (less row (twiceV P))).holds v q.m q.medium.length↔row.eval v<(twiceV P).eval v from less_ ..,double_size q P v valid]
  rcases i with ⟨a,bra⟩|i
  · have loc:=where_.trans (left_old q.i a bra)
    have early:row.eval v<(list_ q.i.gs q.i.x q.i.z).length+(list_ q.i.gs q.i.x q.i.z).length:=by
      have own:=a.isLt;cases bra <;>simp only [offset,Bool.false_eq_true,↓reduceIte,Nat.zero_add] at loc <;>omega
    rw [if_pos early,old]
    obtain ⟨run_,pos⟩:=picked q P row (fun b j=>QuantumKernelRow.plan true true b P j) q.m q.medium.length U v valid bra a loc
    rw [run_];exact usual q true bra (fun _=>rfl) (Or.inr rfl) P _ v U valid a pos len wires fee
  · have loc:=where_.trans (left_open q.i i)
    rw [if_neg (by omega)];apply QuantumKernelEquality.read q P _ v U valid i _ fee
    change row.eval v-(twiceV P).eval v=_;rw [loc,double_size q P v valid];omega
theorem right_call (q:Query true) (side:q.isLeft=false) (P:Params k) (row:Term k) (v:Fin k→ℕ) (U:ℕ)
    (valid:Valid q P v) (a:Segment q.i.gs q.i.x q.i.z) (where_:row.eval v=(rightId q.i.gs q.i.x q.i.z a).val)
    (same:q.localID true=(rightId q.i.gs q.i.x q.i.z a).val)
    (len:length q.i<U) (wires:q.i.n<U) (fee:QuantumMatrixPass.width (length q.i)≤U):
    text_ U q.m q.medium.length (call true false P row) v=(rightData q a).packet:=by
  obtain ⟨a,bra⟩:=a
  rw [call,if_pos rfl,if_neg (by decide),old]
  have loc:=where_.trans (right_old q.i a bra)
  obtain ⟨run_,pos⟩:=picked q P row (fun b j=>QuantumKernelRow.plan true false b P j) q.m q.medium.length U v valid bra a loc
  rw [run_];exact QuantumKernelRow.right q side bra P _ v U valid a pos same len wires fee
#print axioms left_call
#print axioms right_call
end Paper7.QuantumKernelDispatch
end
