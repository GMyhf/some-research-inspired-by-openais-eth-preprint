import Paper7.QuantumKernelLayout
import Paper7.QuantumKernelSegmentRead
import Paper7.QuantumKernelFinalSpin

/-! Terminal matrix words use the original circuit end date, the
incoming wire source, and the measured, fixed, or unmeasured final bit. -/
noncomputable section
namespace Paper7.QuantumKernelTerminalRead
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumDoubled QuantumKernelRequest QuantumLocalArchive
open QuantumKernelLayout QuantumKernelLookup QuantumEndpointScan QuantumLocalPrevious
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
def Z (P:Params k) (i:Term k):Rel k:=.read ((zb P).plus i)
def mask (P:Params k) (i:Term k):Rel k:=.read ((P 4).plus i)
def live (P:Params k) (i:Term k):Rel k:=prior (P 0) (P 7) i
def final_ (P:Params k):Rel k:=finalRead (spin P) ((E0 P).plus (E0 P)) (P 5)
def emit (P:Params k) (i:Term k) (bra:Bool) (out:Rel k):Plan k:=
  QuantumKernelLookup.segment (P 0) (mat P) (P 7) i (xb P) (ports P bra) out
theorem Z_ (q:Query s) (P:Params k) (i:Term k) (v:Fin k→ℕ) (valid:Valid q P v) (j:Fin q.i.n) (id_:i.eval v=j.val):
    (Z P i).holds v q.m q.medium.length↔q.i.z j=true:=by
  obtain ⟨room,actual⟩:=basis q true j;have addr:((zb P).plus i).eval v=basisAt true q.i.n+j.val:=by
    change (zb P).eval v+i.eval v=_;rw [(basis_ q P v valid).2,id_];rfl
  change _<q.medium.length ∧ q.m (_:ℕ)=true↔_;rw [addr,and_iff_right room,actual];rfl
theorem mask_ (q:Query s) (P:Params k) (i:Term k) (v:Fin k→ℕ) (valid:Valid q P v) (j:Fin q.i.n) (id_:i.eval v=j.val):
    (mask P i).holds v q.m q.medium.length↔j∈q.i.J:=by
  have addr:((P 4).plus i).eval v=q.pMask+j.val:=by change (P 4).eval v+i.eval v=_;rw [valid 4,id_];rfl
  have room:q.pMask+j.val<q.medium.length:=by rw [medium_size];unfold Query.pGate Query.pMat Query.pSpin;have h:=j.isLt;omega
  change _<q.medium.length ∧ q.m (_:ℕ)=true↔_;rw [addr,and_iff_right room,masking,decide_eq_true_eq]
theorem live_ (q:Query s) (P:Params k) (i:Term k) (v:Fin k→ℕ) (valid:Valid q P v) (j:Fin q.i.n) (id_:i.eval v=j.val):
    (live P i).holds v q.m q.medium.length↔j∈support q.i.gs:=by
  have size:(P 0).eval v=length q.i:=valid 0
  have t:(P 7).eval v=q.i.gs.length:=valid 7
  have from_:=prior_ (P 0) (P 7) i v q.m q.medium.length (size.symm ▸ ready q) (by rw [size,t];exact (ready q).count) j id_
  have actual:=earlier q.i.gs q.i.gs.length j;rw [List.take_length] at actual
  rw [live,from_,t];exact actual.symm
theorem final_bit (q:Query true) (side:q.isLeft=false) (j:OpenWire q.i.gs q.i.J) (bra:Bool)
    (where_:q.localID true=(rightId q.i.gs q.i.x q.i.z (QuantumTerminal.index q.i.gs q.i.x q.i.z j.val,bra)).val)
    (P:Params k) (v:Fin k→ℕ) (valid:Valid q P v):
    (final_ P).holds v q.m q.medium.length↔finalBit (q.vector∘edgeId q.i.gs q.i.J) bra j=true:=by
  exact finalRead_ q side j bra where_ _ _ _ v (spin_ q P v valid)
    (by change (E0 P).eval v+(E0 P).eval v=_;rw [E0_ q P v valid]) (valid 5)
theorem value (q:Query s) (P:Params k) (v:Fin k→ℕ) (U:ℕ) (valid:Valid q P v) (bra:Bool) (yes:bra=true→s=true)
    (i:Term k) (j:Fin q.i.n) (id_:i.eval v=j.val) (out:Rel k) (y:Bool)
    (bit_:out.holds v q.m q.medium.length↔y=true) (fee:QuantumMatrixPass.width (length q.i)≤U):
    text_ U q.m q.medium.length (emit P i bra out) v=QuantumLocalArithmetic.words (QuantumMatrixPass.width (length q.i)) (wire q.i.gs q.i.x (q.layer bra) j y):=by
  have last_:(P 7).eval v=q.i.gs.length:=valid 7
  have word_:=segment_ q bra yes (P 0) (mat P) (P 7) i (xb P) (ports P bra) out v U j y (valid 0) (mat_ q P v valid)
    (basis_ q P v valid).1 (ports_ q P v bra valid) id_ last_.le fee bit_
  simpa only [last_,List.take_length,wire] using word_
#print axioms final_bit
#print axioms value
end Paper7.QuantumKernelTerminalRead
end
