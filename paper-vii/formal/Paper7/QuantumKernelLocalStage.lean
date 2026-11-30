import Paper7.QuantumKernelChronology
import Paper7.QuantumKernelGateRead
import Paper7.QuantumKernelSegmentRead

/-! Decode a local two-wire or segment entry at the original stage.
Both the chronological date and the wire are found on the physical
input. Only the selected local tensor is emitted. -/
noncomputable section
namespace Paper7.QuantumKernelLocalStage
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumKernelRequest QuantumKernelChronology QuantumLocalArchive
open QuantumKernelLayout QuantumEndpointFile QuantumKernelLookup NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
def gate (P:Params k) (r:Term k) (bra:Bool):Plan k:=
  let Q:=up P
  scanDate P r false (pair_ (Q 0) (QuantumKernelLayout.gate Q) index (ports Q bra) r.up)
def segment (P:Params k) (r:Term k) (side bra:Bool):Plan k:=
  let Q:=up P;let S:=up Q
  scanDate P r side (scanWire Q index side (QuantumKernelLookup.segment (S 0) (mat S) index.up index (xb S) (ports S bra)
    (bit (ports S bra) r.up.up side.toNat)))
theorem gate_value (q:Query b) (P:Params k) (r:Term k) (bra:Bool) (yes:bra=true→b=true) (v:Fin k→ℕ) (U:ℕ)
    (valid:Valid q P v) (e:Event q.i.gs (r.eval v)) (stage:r.eval v<stages q.i.gs) (len:length q.i<U) (fee:QuantumMatrixPass.width (length q.i)≤U):
    text_ U q.m q.medium.length (gate P r bra) v=
      QuantumLocalArithmetic.words (QuantumMatrixPass.width (length q.i)) (tensor (.gate (r.eval v) e.op) (q.layer bra)):=by
  rw [gate,selectedDate q P r false _ v U valid e len]
  let z:=extend v e.d.val;let Q:=up P
  have ok:Valid q Q z:=more q valid e.d.val
  have rv:r.up.eval z=r.eval v:=Term.lifted ..
  have result:=taken q (Q 0) (QuantumKernelLayout.gate Q) index (ports Q bra) r.up z U e.d e.a e.b e.dis e.op e.hit (q.layer bra)
    (by intro j small;rw [ports_ q Q z bra ok,rv];apply stored q bra yes;change 4*r.eval v+j<4*stages q.i.gs;omega)
    (ok 0) (QuantumKernelLayout.gate_ q Q z ok) (index_value ..) fee
  simpa only [rv] using result
theorem segment_value (q:Query b) (P:Params k) (r:Term k) (side bra:Bool) (yes:bra=true→b=true) (v:Fin k→ℕ) (U:ℕ)
    (valid:Valid q P v) (e:Event q.i.gs (r.eval v)) (stage:r.eval v<stages q.i.gs) (len:length q.i<U)
    (wires:q.i.n<U) (fee:QuantumMatrixPass.width (length q.i)≤U):
    let F:=(prepared e.firstPart q.i.x).2;let i:=e.u side
    text_ U q.m q.medium.length (segment P r side bra) v=
      QuantumLocalArithmetic.words (QuantumMatrixPass.width (length q.i))
        (tensor (.segment (F.start i) (.port (port_ (r.eval v) side false)) (F.mat i)) (q.layer bra)):=by
  rw [segment,selectedDate q P r side _ v U valid e len]
  let Q:=up P;let z:=extend v e.d.val
  have ok:Valid q Q z:=more q valid e.d.val
  rw [selectedWire q Q index side _ z U ok e (index_value ..) wires]
  let S:=up Q;let u:=e.u side;let d:=extend z u.val;let out:=bit (ports S bra) r.up.up side.toNat
  have spec:Valid q S d:=more q ok u.val
  have time_:(index:Term (k+1)).up.eval d=e.d.val:=(Term.lifted ..).trans (index_value ..)
  have rv:r.up.up.eval d=r.eval v:=(Term.lifted ..).trans (Term.lifted ..)
  have addr:out.holds d q.m q.medium.length↔q.layer bra (port_ (r.eval v) side false)=true:=by
    simpa only [rv] using input_port q bra yes (ports S bra) r.up.up d side (ports_ q S d bra spec) (rv.symm ▸ stage)
  have value_:=QuantumKernelLookup.segment_ q bra yes (S 0) (mat S) index.up index (xb S) (ports S bra) out d U u
      (q.layer bra (port_ (r.eval v) side false)) (spec 0) (mat_ q S d spec) (basis_ q S d spec).1
      (ports_ q S d bra spec) (index_value ..) (time_.symm ▸ e.d.isLt.le) fee addr
  simpa only [time_,e.pre,tensor,End.read] using value_
#print axioms gate_value
#print axioms segment_value
end Paper7.QuantumKernelLocalStage
end
