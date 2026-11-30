import Paper7.QuantumKernelLayers

/-! On a doubled terminal, the final spin is located from its actual
incident-edge input. Among all late edges exactly one has the required
terminal wire and layer. No free-wire prefix rank is supplied. -/
set_option maxRecDepth 8192
noncomputable section
namespace Paper7.QuantumKernelRequest
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumDoubled
open NativeDfsLeaf QuantumEndpointScan QuantumLocalEntries WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBarePhysicalField PermissionBareRecordRelation
theorem late_edge (gs:List (Gate n)) (J:Finset (Fin n)) (e:Fin (span gs J)):
    base gs+base gs≤e.val↔∃(i:OpenWire gs J)(a:Bool),e=edgeId gs J (.inr (i,a)):=by
  obtain ⟨j,rfl⟩:=(edgeId gs J).surjective e
  rcases j with (old|⟨i,a⟩)
  · have occupied:∀(b:Bool)(i:Fin (base gs)),(edgeId gs J (oldEdge b i)).val<base gs+base gs:=by
      intro b i;rw [shift_old];have h:=i.isLt;cases b <;>simp only [offset,Bool.false_eq_true,↓reduceIte] <;>omega
    have h:(edgeId gs J (.inl old)).val<base gs+base gs:=by rcases old with j|j;exact occupied false j;exact occupied true j
    constructor
    · omega
    · rintro ⟨i,a,f⟩;have:= (edgeId gs J).injective f;contradiction
  · constructor
    · exact fun _=>⟨i,a,rfl⟩
    · intro _;rw [shift_final];omega
theorem right_when (q:Query true) (side:q.isLeft=false) (e:Fin (edges true q.i)) (yes:q.vector e=true):
    (Rname q.i.gs q.i.x q.i.z q.i.J e).val=q.localID true:=by
  change q.full (!q.isLeft) e=true at yes;rw [side] at yes
  change (if filter_ true (le true q.i) (re true q.i) (q.localID true) e then q.σ e else false)=true at yes
  split at yes
  · rename_i active;simp only [filter_,↓reduceIte,decide_eq_true_eq] at active;exact active.symm
  · contradiction
theorem only_final (q:Query true) (side:q.isLeft=false) (i:OpenWire q.i.gs q.i.J) (a:Bool)
    (address:q.localID true=(rightId q.i.gs q.i.x q.i.z (QuantumTerminal.index q.i.gs q.i.x q.i.z i.val,a)).val):
    (∃e:Fin (edges true q.i),base q.i.gs+base q.i.gs≤e.val ∧ q.vector e=true) ↔
      finalBit (q.vector∘edgeId q.i.gs q.i.J) a i=true:=by
  let I:=edgeId q.i.gs q.i.J
  constructor
  · rintro ⟨e,late,on_⟩;obtain ⟨j,b,rfl⟩:=(late_edge _ _ e).mp late
    have val_:=(right_when q side _ on_).trans address
    have names:= (rightId q.i.gs q.i.x q.i.z).injective (Fin.ext (by
      simpa only [Rname,Equiv.symm_apply_apply,QuantumDoubled.right] using val_))
    have sides:b=a:=congrArg Prod.snd names
    have wires:=congrArg (fun v:Segment q.i.gs q.i.x q.i.z=>v.1.val) names
    change QuantumTerminal.sizeB q.i.gs q.i.x+j.val.val=QuantumTerminal.sizeB q.i.gs q.i.x+i.val.val at wires
    have same:j=i:=Subtype.ext (Fin.ext (Nat.add_left_cancel wires))
    subst j;subst b;exact on_
  · intro h;refine ⟨I (.inr (i,a)),?_,h⟩;exact (late_edge _ _ _).mpr ⟨i,a,rfl⟩
def finalRead (b lo E:Term k):Rel k:=.ex E (.and (.not (.pure_ (less index lo.up))) (.read (b.up.plus index)))
theorem finalRead_ (q:Query true) (side:q.isLeft=false) (i:OpenWire q.i.gs q.i.J) (a:Bool)
    (address:q.localID true=(rightId q.i.gs q.i.x q.i.z (QuantumTerminal.index q.i.gs q.i.x q.i.z i.val,a)).val)
    (b lo E:Term k) (v:Fin k→ℕ) (pos:b.eval v=q.pSpin) (split_:lo.eval v=base q.i.gs+base q.i.gs)
    (count:E.eval v=edges true q.i):
    (finalRead b lo E).holds v q.m q.medium.length↔finalBit (q.vector∘edgeId q.i.gs q.i.J) a i=true:=by
  rw [←only_final q side i a address]
  change (∃e<E.eval v,(¬(less index lo.up).holds (extend v e)) ∧
    ((b.up.plus index).eval (extend v e)<q.medium.length ∧ q.m ((b.up.plus index).eval (extend v e):ℕ)=true))↔_
  simp only [less_,index_value,Term.lifted,Term.plus,Term.eval,Bin.eval,count,pos,split_,Nat.not_lt]
  have room (e:Fin (edges true q.i)):q.pSpin+e.val<q.medium.length:=by
    rw [medium_size];unfold Query.pGate Query.pMat;have h:=e.isLt;omega
  constructor
  · rintro ⟨e,h,late,_,b'⟩;let k:Fin (edges true q.i):=⟨e,h⟩
    change q.m (q.pSpin+e:ℕ)=true at b'
    have got:q.vector k=true:=(spins_ q k).symm.trans b'
    exact ⟨k,late,got⟩
  · rintro ⟨e,h,b'⟩;exact ⟨e.val,e.isLt,h,room e,(spins_ q e).trans b'⟩
#print axioms finalRead_
end Paper7.QuantumKernelRequest
end
