import Paper7.QuantumKernelInternalRows
import Paper7.QuantumKernelTerminalPacket

/-! Exact original local value at every internal source row, with the
physical gate-date and wire scans performed inside the same input call. -/
noncomputable section
namespace Paper7.QuantumKernelInternal
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumLocalArchive
open QuantumKernelRequest QuantumKernelLayout QuantumKernelChronology QuantumKernelBits QuantumKernelPacked QuantumEndpointFile
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField
theorem last_eq (row r:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ):
    (Rel.pure_ (.eq row ((base3 r).plus (.constant 2)))).holds v m C↔row.eval v=3*r.eval v+2:=by
  simp only [Rel.holds,Test.holds,base3,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem first_eq (row r:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ):
    (Rel.pure_ (.eq row (base3 r))).holds v m C↔row.eval v=3*r.eval v:=by
  simp only [Rel.holds,Test.holds,base3,Term.times_value,Term.eval]
theorem gate_body (q:Query b) (P:Params k) (left bra:Bool) (yes:bra=true→b=true) (row r:Term k) (v:Fin k→ℕ) (U:ℕ)
    (valid:Valid q P v) (a:Fin (list_ q.i.gs q.i.x q.i.z).length) (loc:row.eval v=a.val) (idx:a.val=3*r.eval v+2)
    (e:Event q.i.gs (r.eval v)) (stage:r.eval v<stages q.i.gs) (len:length q.i<U) (fee:QuantumMatrixPass.width (length q.i)≤U):
    text_ U q.m q.medium.length (body P left bra row r) v=
      (normal (QuantumMatrixPass.width (length q.i)) bra (halfValue left (list_ q.i.gs q.i.x q.i.z)[a.val] (q.layer bra))).packet:=by
  have w:=QuantumKernelTerminalPacket.width_ q P v valid
  have f_:(W P).eval v≤U:=w.symm ▸ fee
  rw [gates e q.i.x q.i.z a idx];cases left
  · rw [body,if_neg (by decide),switch_,last_eq,if_pos (loc.trans idx),←w];exact unit_value _ _ _ _ _ _ f_
  · rw [body,if_pos rfl,switch_,last_eq,if_pos (loc.trans idx),←w]
    apply normal_ _ _ _ _ _ _ _ _ f_;rw [w]
    exact QuantumKernelLocalStage.gate_value q P r bra yes v U valid e stage len fee
theorem segment_body (q:Query b) (P:Params k) (left bra side:Bool) (yes:bra=true→b=true) (row r:Term k) (v:Fin k→ℕ) (U:ℕ)
    (valid:Valid q P v) (a:Fin (list_ q.i.gs q.i.x q.i.z).length) (loc:row.eval v=a.val) (idx:a.val=slot (r.eval v) side)
    (e:Event q.i.gs (r.eval v)) (stage:r.eval v<stages q.i.gs) (len:length q.i<U) (wires:q.i.n<U) (fee:QuantumMatrixPass.width (length q.i)≤U):
    text_ U q.m q.medium.length (body P left bra row r) v=
      (normal (QuantumMatrixPass.width (length q.i)) bra (halfValue left (list_ q.i.gs q.i.x q.i.z)[a.val] (q.layer bra))).packet:=by
  have w:=QuantumKernelTerminalPacket.width_ q P v valid
  have f_:(W P).eval v≤U:=w.symm ▸ fee
  have pos:row.eval v=3*r.eval v+side.toNat:=loc.trans idx
  have not_:row.eval v≠3*r.eval v+2:=by cases side <;>simp_all;omega
  rw [segments e q.i.x q.i.z a side idx];cases left
  · rw [body,if_neg (by decide),switch_,last_eq,if_neg not_,switch_,first_eq,←w]
    cases side with
    | false=>
      rw [if_pos (by simpa using pos)];apply normal_ _ _ _ _ _ _ _ _ f_;rw [w]
      exact QuantumKernelLocalStage.segment_value q P r false bra yes v U valid e stage len wires fee
    | true=>
      rw [if_neg (by simp only [Bool.toNat_true] at pos;omega)];apply normal_ _ _ _ _ _ _ _ _ f_;rw [w]
      exact QuantumKernelLocalStage.segment_value q P r true bra yes v U valid e stage len wires fee
  · rw [body,if_pos rfl,switch_,last_eq,if_neg not_,←w];exact unit_value _ _ _ _ _ _ f_
theorem internal (q:Query b) (P:Params k) (left bra:Bool) (yes:bra=true→b=true) (row:Term k) (v:Fin k→ℕ) (U:ℕ)
    (valid:Valid q P v) (a:Fin (list_ q.i.gs q.i.x q.i.z).length) (loc:row.eval v=a.val) (early:a.val<3*stages q.i.gs)
    (len:length q.i<U) (wires:q.i.n<U) (fee:QuantumMatrixPass.width (length q.i)≤U):
    text_ U q.m q.medium.length (plan P left bra row) v=
      (normal (QuantumMatrixPass.width (length q.i)) bra (halfValue left (list_ q.i.gs q.i.x q.i.z)[a.val] (q.layer bra))).packet:=by
  let t:=row.eval v/3;let Q:=up P;let z:=extend v t
  have stage:t<stages q.i.gs:=by unfold t;omega
  have cap:t<U:=stage.trans_le ((QuantumEndpointScan.stages_le q.i.gs).trans ((ready q).count.trans len.le))
  rw [plan,selected_ _ _ _ _ _ t _ cap (fun j _=>candidate_ row v q.m q.medium.length j)]
  have ok:Valid q Q z:=more q valid t
  have now:(index:Term (k+1)).eval z=t:=index_value ..
  have addr:row.up.eval z=a.val:=(Term.lifted ..).trans loc
  obtain ⟨e⟩:=exists_event q.i.gs ((index:Term (k+1)).eval z) (now.symm ▸ stage)
  by_cases gate_:a.val=3*t+2
  · exact gate_body q Q left bra yes row.up index z U ok a addr (by rwa [now]) e (now.symm ▸ stage) len fee
  · have options:a.val=3*t ∨ a.val=3*t+1:=by unfold t at *;omega
    rcases options with f|g
    · exact segment_body q Q left bra false yes row.up index z U ok a addr (by rw [slot,now];simpa using f) e (now.symm ▸ stage) len wires fee
    · exact segment_body q Q left bra true yes row.up index z U ok a addr (by rw [slot,now];exact g) e (now.symm ▸ stage) len wires fee
#print axioms internal
end Paper7.QuantumKernelInternal
end
