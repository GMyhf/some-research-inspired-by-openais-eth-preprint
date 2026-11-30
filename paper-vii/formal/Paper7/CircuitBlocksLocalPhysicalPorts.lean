import Paper7.CircuitBlocksLocalEquality
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativePhysicalSlots

noncomputable def lhsMask (O:Owners w g b) (p:Program (Gate (Fin w)) g) (v:(chain O p).Vertex) (e:Fin (wires O p*2)):Bool:=
  decide (leftId O p e=vertexId O p v)
noncomputable def rhsMask (O:Owners w g b) (p:Program (Gate (Fin w)) g) (u:(chain O p).Wire) (e:Fin (wires O p*2)):Bool:=
  decide (rightId O p e=wireId O p u)

theorem on_left (O:Owners w g b) (p:Program (Gate (Fin w)) g) (v:(chain O p).Vertex) (e:(chain O p).Wire×Bool):
    lhsMask O p v (edgeId O p e)=true↔(chain O p).endpoint e=v:=by
  simp only [lhsMask,leftId,Equiv.symm_apply_apply,decide_eq_true_eq,Equiv.apply_eq_iff_eq]
theorem on_right (O:Owners w g b) (p:Program (Gate (Fin w)) g) (u:(chain O p).Wire) (e:(chain O p).Wire×Bool):
    rhsMask O p u (edgeId O p e)=true↔e.1=u:=by
  simp only [rhsMask,rightId,Equiv.symm_apply_apply,decide_eq_true_eq,Equiv.apply_eq_iff_eq]

noncomputable def blockEdge (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (i:Fin (arity O p j)):Fin (wires O p*2):=
  edgeId O p (.inl ((portOrder O p j).symm i).val,false)

theorem sorted_block (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b):
    (List.finRange (arity O p j)).map (blockEdge O p j)=slots (lhsMask O p (.inl j)):=by
  let C:=chain O p;let mask:=lhsMask O p (.inl j);let l:=blockEdge O p j
  have sorted_:List.Pairwise (·<·) ((List.finRange (arity O p j)).map l):=(List.pairwise_lt_finRange _).map l (by
    intro a b h;apply physical_order O p j
    simpa only [Equiv.apply_symm_apply] using h)
  have full:List.Pairwise (·<·) (slots mask):=(List.pairwise_lt_finRange _).filter _
  apply List.Sorted.eq_of_mem_iff sorted_ full
  intro e
  rw [List.mem_map,member]
  constructor
  · rintro ⟨i,_,rfl⟩;let q:=(portOrder O p j).symm i;apply (on_left O p (.inl j) (.inl q.val,false)).2
    exact congrArg Sum.inl q.property
  · intro seen;let wire:=(edgeId O p).symm e;have restore:edgeId O p wire=e:=(edgeId O p).apply_symm_apply _
    have home:C.endpoint wire=.inl j:=(on_left O p (.inl j) wire).1 (restore ▸ seen)
    obtain ⟨q,eq⟩:=(C.block_bijective j).2 ⟨wire,home⟩
    refine ⟨portOrder O p j q,List.mem_finRange _,?_⟩
    change edgeId O p (.inl ((portOrder O p j).symm (portOrder O p j q)).val,false)=e
    rw [Equiv.symm_apply_apply]
    exact (congrArg (edgeId O p) (congrArg Subtype.val eq)).trans restore

theorem block_packet (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (X:Fin (wires O p*2)→Bool):
    packet (lhsMask O p (.inl j)) X=List.ofFn (fun i=>X (blockEdge O p j i)):=by
  rw [packet,←sorted_block,List.map_map,List.ofFn_eq_map];rfl

theorem block_value (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (X:Fin (wires O p*2)→Bool):
    (graph O p o).lval (.inl j) (X∘edgeId O p)=localCount O p o j (fun q=>X (blockEdge O p j (portOrder O p j q))):=by
  apply congrArg (localCount O p o j);funext q
  change X (edgeId O p (.inl q.val,false))=X (edgeId O p (.inl ((portOrder O p j).symm (portOrder O p j q)).val,false))
  rw [Equiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
theorem copy_value (O:Owners w g b) (p:Program (Gate (Fin w)) g) (q:(chain O p).Pin) (o:Fin g) (X:Fin (wires O p*2)→Bool):
    (graph O p o).lval (.inr q) (X∘edgeId O p)=((equality (packet (lhsMask O p (.inr q)) X)).toNat:ℤ):=by
  classical
  let C:=chain O p;let f:=lhsMask O p (.inr q);let e0:=edgeId O p (.inl q,true)
  have yes:f e0=true:=(on_left ..).2 rfl
  have complete:equality (packet f X)=true↔∀u:C.ports (.inr q),X (edgeId O p u.val)=X e0:=by
    rw [packet_eq f X e0 yes]
    constructor
    · intro all_ u;exact all_ _ ((on_left ..).2 u.property)
    · intro all_ e inside;let z:=(edgeId O p).symm e;have at_:edgeId O p z=e:=(edgeId O p).apply_symm_apply e
      exact (congrArg X at_).symm.trans (all_ ⟨z,(on_left ..).1 (at_ ▸ inside)⟩)
  dsimp only [graph,Chain.network,SourceHost.subdivide,NativeNetwork.ofTables,Chain.tables,Function.comp_apply,Chain.leaf]
  split_ifs with active
  · exact (congrArg (fun y:Bool=>(y.toNat:ℤ)) (complete.mpr active)).symm
  · have zero:equality (packet f X)=false:=Bool.eq_false_iff.mpr (fun val=>active (complete.mp val))
    exact (congrArg (fun y:Bool=>(y.toNat:ℤ)) zero).symm

theorem subdivision_value (O:Owners w g b) (p:Program (Gate (Fin w)) g) (u:(chain O p).Wire) (o:Fin g) (X:Fin (wires O p*2)→Bool):
    (graph O p o).rval u (X∘edgeId O p)=((equality (packet (rhsMask O p u) X)).toNat:ℤ):=by
  classical
  let f:=rhsMask O p u;let l:=edgeId O p (u,false);let r:=edgeId O p (u,true)
  have yes:f l=true:=(on_right ..).2 rfl
  have complete:equality (packet f X)=true↔X l=X r:=by
    rw [packet_eq f X l yes]
    constructor
    · intro a;exact (a r ((on_right ..).2 rfl)).symm
    · intro eq e at_;let z:=(edgeId O p).symm e;have re:edgeId O p z=e:=(edgeId O p).apply_symm_apply e
      have first:z.1=u:=(on_right ..).1 (re ▸ at_)
      rcases z with ⟨a,t⟩;change a=u at first;subst a
      cases t with
      | false=>exact (congrArg X re).symm
      | true=>exact (congrArg X re).symm.trans eq.symm
  change (if X l=X r then (1:ℤ) else 0)=_
  change (if X l=X r then (1:ℤ) else 0)=((equality (packet f X)).toNat:ℤ)
  cases val:equality (packet f X) with
  | true=>rw [if_pos (complete.mp val)];rfl
  | false=>rw [if_neg (fun h=>Bool.noConfusion ((complete.mpr h).symm.trans val))];rfl

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.block_packet
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.copy_value
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.subdivision_value

