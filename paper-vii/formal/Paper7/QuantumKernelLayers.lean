import Paper7.QuantumKernelBasis

/-! Convert a ket or bra edge of the source tensor directly to its
physical position in the expanded ordered port word. -/
noncomputable section
namespace Paper7.QuantumKernelRequest
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumDoubled
open QuantumLocalArchive QuantumEndpointScan QuantumLocalPrevious NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
def Query.vector (q:Query s):=q.full (!q.isLeft)
def Query.layer (q:Query s) (bra:Bool):ℕ→Bool:=
  fun e=>if e<base q.i.gs then QuantumNetwork.extend q.vector (offset bra (base q.i.gs)+e) else false
theorem old_range (q:Query s) (bra:Bool) (yes:bra=true→s=true) (e:ℕ) (h:e<base q.i.gs):
    offset bra (base q.i.gs)+e<edges s q.i:=by
  cases s <;>cases bra <;>simp_all [offset,edges,span] <;>omega
theorem stored (q:Query s) (bra:Bool) (yes:bra=true→s=true) (e:ℕ) (ep:e<base q.i.gs):
    let b:=q.pSpin+offset bra (base q.i.gs);b+e<q.medium.length ∧ q.m (b+e:ℕ)=q.layer bra e:=by
  have h:=old_range q bra yes e ep
  have point:=spins_ q ⟨_,h⟩
  rw [medium_size];constructor
  · unfold Query.pGate Query.pMat;omega
  · rw [Nat.add_assoc];simpa only [Query.layer,if_pos ep,QuantumNetwork.extend,dif_pos h,Query.vector] using point
theorem plain (q:Query false):q.layer false=QuantumNetwork.extend q.vector:=by
  funext e;by_cases h:e<base q.i.gs
  · simp [Query.layer,h,offset]
  · have h':¬e<4*stages q.i.gs:=h; simp [Query.layer,h',QuantumNetwork.extend,edges,base] at *
theorem doubled (q:Query true) (bra:Bool):
    q.layer bra=QuantumNetwork.extend (oldBits bra (q.vector∘edgeId q.i.gs q.i.J)):=by
  funext e;by_cases h:e<base q.i.gs
  · let i:Fin (base q.i.gs):=⟨e,h⟩;let j:=edgeId q.i.gs q.i.J (oldEdge bra i)
    have v:j.val=offset bra (base q.i.gs)+e:=shift_old ..;have fit:=old_range q bra (fun _=>rfl) e h
    have h':e<4*stages q.i.gs:=h
    simp only [Query.layer,if_pos h,QuantumNetwork.extend,dif_pos fit,dif_pos h',oldBits,Function.comp_apply]
    apply congrArg q.vector;exact Fin.ext v.symm
  · have h':¬e<4*stages q.i.gs:=h; simp [Query.layer,h',QuantumNetwork.extend,base] at *
theorem ingress (q:Query s) (bra:Bool) (yes:bra=true→s=true) (a b l t u:Term k) (v:Fin k→ℕ) (i:Fin q.i.n)
    (posA:a.eval v=basisAt false q.i.n) (posB:b.eval v=q.pSpin+offset bra (base q.i.gs))
    (size:l.eval v=length q.i) (prefix_:t.eval v≤length q.i) (id_:u.eval v=i.val):
    (incoming a b l t u).holds v q.m q.medium.length ↔((prepared (q.i.gs.take (t.eval v)) q.i.x).2.start i).read (q.layer bra)=true:=by
  refine read_exact q.i.x a b l t u v q.m q.medium.length (size.symm ▸ ready q) (size.symm ▸ prefix_) i id_ ?_ (q.layer bra) ?_
  · rw [posA];exact basis q false i
  · intro e h;rw [posB];exact stored q bra yes e h
#print axioms ingress
end Paper7.QuantumKernelRequest
end
