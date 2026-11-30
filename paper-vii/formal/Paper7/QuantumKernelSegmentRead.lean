import Paper7.QuantumKernelMatrixRead
import Paper7.QuantumKernelLayers

/-! Use the predecessor selected by the actual incidence bank as the
column bit of the segment's computed prefix matrix. The output bit
may be a source port, a fixed boundary bit, or a sampled terminal. -/
noncomputable section
namespace Paper7.QuantumKernelLookup
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumKernelRequest QuantumKernelBits QuantumLocalArchive
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
def segment (l p t i a b:Term k) (out:Rel k):Plan k:=
  pickBit out (fun y=>pickBit (QuantumLocalPrevious.incoming a b l t i) (fun x=>matrix l p t i y x))
theorem segment_ (q:Query s) (bra:Bool) (yes:bra=true→s=true) (l p t i a b:Term k) (out:Rel k) (v:Fin k→ℕ)
    (U:ℕ) (u:Fin q.i.n) (y:Bool) (size:l.eval v=length q.i) (baseMat:p.eval v=q.pMat)
    (origin:a.eval v=basisAt false q.i.n) (ports:b.eval v=q.pSpin+offset bra (base q.i.gs))
    (wire:i.eval v=u.val) (date:t.eval v≤q.i.gs.length) (fee:QuantumMatrixPass.width (length q.i)≤U)
    (target:out.holds v q.m q.medium.length↔y=true):
    let F:=(prepared (q.i.gs.take (t.eval v)) q.i.x).2
    text_ U q.m q.medium.length (segment l p t i a b out) v=
       QuantumLocalArithmetic.words (QuantumMatrixPass.width (length q.i)) (F.mat u y ((F.start u).read (q.layer bra))):=by
  have past:=ingress q bra yes a b l t i v u origin ports size (date.trans (ready q).count) wire
  rw [segment,pick_ _ _ _ _ _ _ _ target,pick_ _ _ _ _ _ _ _ past]
  exact matrix_ q l p t i v U u _ _ size baseMat wire date fee
theorem input_port (q:Query s) (bra:Bool) (yes:bra=true→s=true) (b r:Term k) (v:Fin k→ℕ) (right:Bool)
    (ports:b.eval v=q.pSpin+offset bra (base q.i.gs)) (valid:r.eval v<stages q.i.gs):
    (Rel.read ((b.plus ((Term.constant 4).times r)).plus (.constant right.toNat))).holds v q.m q.medium.length
    ↔q.layer bra (QuantumEndpointFile.port_ (r.eval v) right false)=true:=by
  let e:=4*r.eval v+right.toNat
  have ep:e<base q.i.gs:=by change 4*r.eval v+right.toNat<4*stages q.i.gs;cases right <;>simp <;>omega
  obtain ⟨room,entry⟩:=stored q bra yes e ep
  change (b.eval v+4*r.eval v+right.toNat<q.medium.length ∧ q.m (b.eval v+4*r.eval v+right.toNat:ℕ)=true)↔_
  rw [Nat.add_assoc,ports,and_iff_right room,entry];rfl
#print axioms segment_
end Paper7.QuantumKernelLookup
end
