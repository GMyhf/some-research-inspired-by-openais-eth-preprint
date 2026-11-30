import Paper7.QuantumKernelTerminalPacket

/-! On an equality vertex the two free-terminal edges are read at its
actual dense ket and bra addresses. Return the corresponding Kronecker
delta in the same signed four-coordinate output format. -/
noncomputable section
namespace Paper7.QuantumKernelEquality
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumDoubled QuantumLocalArchive
open QuantumKernelRequest QuantumKernelLayout QuantumKernelPacket QuantumKernelBits QuantumKernelPacked
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
def pos (P:Params k) (bra:Bool) (j:Term k):Term k:=
  (spin P).plus ((((E0 P).plus (E0 P)).plus (if bra then P 3 else .constant 0)).plus j)
def R (P:Params k) (bra:Bool) (j:Term k):Rel k:=.read (pos P bra j)
def plan (P:Params k) (j:Term k):Plan k:=
  pickBit (R P false j) (fun a=>pickBit (R P true j) (fun b=>oriented_ (W P) false (canonical (decide (a=b)) (W P))))
theorem bit (q:Query true) (P:Params k) (v:Fin k→ℕ) (valid:Valid q P v) (j:Term k) (i:OpenWire q.i.gs q.i.J)
    (id_:j.eval v=(openId q.i.gs q.i.J i).val) (bra:Bool):
    (R P bra j).holds v q.m q.medium.length↔finalBit (q.vector∘edgeId q.i.gs q.i.J) bra i=true:=by
  let e:=edgeId q.i.gs q.i.J (.inr (i,bra))
  have at_:(pos P bra j).eval v=q.pSpin+e.val:=by
    have ev:e.val=base q.i.gs+base q.i.gs+offset bra (opens q.i.gs q.i.J)+(openId q.i.gs q.i.J i).val:=shift_final _ _ _ _
    rw [ev];cases bra <;>simp only [pos,Term.plus,Term.eval,Bin.eval,Bool.false_eq_true,↓reduceIte,offset,spin_ q P v valid,E0_ q P v valid,valid 3,id_];rfl
  have room:q.pSpin+e.val<q.medium.length:=by rw [medium_size];unfold Query.pGate Query.pMat;have h:e.val<edges true q.i:=e.isLt;omega
  change (pos P bra j).eval v<q.medium.length ∧ q.m ((pos P bra j).eval v:ℕ)=true↔_
  rw [at_,and_iff_right room,spins_];rfl
theorem read (q:Query true) (P:Params k) (j:Term k) (v:Fin k→ℕ) (U:ℕ) (valid:Valid q P v) (i:OpenWire q.i.gs q.i.J)
    (id_:j.eval v=(openId q.i.gs q.i.J i).val) (fee:QuantumMatrixPass.width (length q.i)≤U):
    text_ U q.m q.medium.length (plan P j) v=(normal (QuantumMatrixPass.width (length q.i)) false
      (leftWord q.i.gs q.i.x q.i.z q.i.J (.inr i) (q.vector∘edgeId q.i.gs q.i.J))).packet:=by
  have w:=QuantumKernelTerminalPacket.width_ q P v valid
  rw [plan,pick_ _ _ _ _ _ _ _ (bit q P v valid j i id_ false),pick_ _ _ _ _ _ _ _ (bit q P v valid j i id_ true),←w]
  apply normal_ _ _ _ _ _ _ _ _ (w.symm ▸ fee)
  rw [canonical_ _ _ _ _ _ _ (w.symm ▸ fee),leftWord];by_cases h:finalBit (q.vector∘edgeId q.i.gs q.i.J) false i=finalBit (q.vector∘edgeId q.i.gs q.i.J) true i <;>simp [h]
#print axioms read
end Paper7.QuantumKernelEquality
end
