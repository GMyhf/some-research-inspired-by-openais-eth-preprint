import Paper7.QuantumEndpointCriterion
import Paper7.QuantumEndpointDigits
import Paper7.NativeGraphOriginalSource

/-! The four chronological records carry the native compact graph
format in the D1 edge order. Both local signs are false. The actual
left and right vertex namespaces have the exact tensor-list length. -/
noncomputable section
namespace Paper7.QuantumRawEdgeRows
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumEndpointFile
open NativePhysicalSlots.File NativeGraphTrial NativePhysicalSlots.Stream
def nodes (gs:List (Gate n)):=3*stages gs+n
theorem count_ (gs:List (Gate n)) (x z:Basis n):(list_ gs x z).length=nodes gs:=by
  obtain ⟨space,len⟩:=terminal_slots gs x z
  change (compile gs 0 (QuantumNetwork.start x) z).length=3*stages gs+n
  rw [space,List.length_append,List.length_ofFn,len]
def row (gs:List (Gate n)) (x z:Basis n):ℕ→List Bool:=
  edgeRow (endpoints (endpoint gs x z true) (endpoint gs x z false)) (fun _=>false) (fun _=>false)
def group (gs:List (Gate n)) (x z:Basis n) (r:ℕ):List Bool:=
  let f:=row gs x z;f (4*r)++(f (4*r+1)++(f (4*r+2)++f (4*r+3)))
theorem word (gs:List (Gate n)) (x z:Basis n) (r:Fin (stages gs)) (s out:Bool):
    let j:=edge gs r s out;let w:=(nodes gs).size
    row gs x z j.val=CircuitEncoding.Code.field w (3*r.val+2)++
      (CircuitEncoding.Code.field w (endpoint gs x z false j).val++[false,false]):=by
  let j:=edge gs r s out
  have l:(endpoint gs x z true j).val=3*r.val+2:=
    ((endpoint_iff gs x z r true s out (3*r.val+2)).mp rfl).symm
  dsimp only;unfold row edgeRow
  simp only [edgeIndex,bitAt,dif_pos (edge gs r s out).isLt,Bool.false_eq_true,↓reduceIte,endpoints,count_]
  change CircuitEncoding.Code.field (nodes gs).size (endpoint gs x z true j).val++_=_
  rw [l]
theorem blocks (gs:List (Gate n)) (x z:Basis n):
    rawEdges (endpoint gs x z true) (endpoint gs x z false) (fun _=>false) (fun _=>false)=
      (List.range (stages gs)).flatMap (group gs x z):=by
  let G:=stages gs;let f:=row gs x z
  change (List.range (4*G)).flatMap f=_
  rw [Nat.mul_comm 4 G,range_blocks,List.flatMap_assoc];apply List.flatMap_congr;intro j _
  change f (j*4+0)++(f (j*4+1)++(f (j*4+2)++(f (j*4+3)++[])))=_
  simp only [Nat.add_zero,List.append_nil,Nat.mul_comm j 4,group,f]
theorem bits_ (u:ℕ):BitStream.addressWidth (u+1)=u.size:=by
  apply Nat.le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.size_le.mp le_rfl)
  · exact Nat.size_le.mpr (Nat.le_pow_clog (by decide) _)
#print axioms word
#print axioms blocks
end Paper7.QuantumRawEdgeRows
end
