import Paper7.DNNFOriginalPublicFileDispatch

/-! Slot numbering is strictly contiguous. The writer can read the two
lanes of consecutive positions and remove precisely the disabled bits. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
open WordSimulation.MultiTape UniformTableau

def chunks (K : ℕ) (f : Section→Chunk) (ss : List Section):=ss.flatMap (fun s=>chunkList K (f s))
theorem chunks_length (K : ℕ) (f : Section→Chunk) (ss : List Section):(chunks K f ss).length=ss.length*K:=by
  induction ss with
  | nil=>simp [chunks]
  | cons s ss ih=>change (chunkList K (f s)++chunks K f ss).length=_;simp only [List.length_append,chunkList,List.length_map,List.length_range,ih,List.length_cons,Nat.succ_mul];omega

theorem chunks_index (K : ℕ) (f : Section→Chunk) (ss : List Section) (j : ℕ) (hj:j<ss.length*K):
    (chunks K f ss)[j]'(by rw [chunks_length];exact hj)=slot K f ss j:=by
  induction ss generalizing j with
  | nil=>simp at hj
  | cons s ss ih=>
    have len:(chunkList K (f s)).length=K:=by simp [chunkList]
    change (chunkList K (f s)++chunks K f ss)[j]'_= _
    by_cases lo:j<K
    · rw [slot,if_pos lo,List.getElem_append_left (lo.trans_eq len.symm)]
      change ((List.range K).map (f s).pair)[j]'(by simpa using lo)=_
      rw [List.getElem_map,List.getElem_range]
    · have h:j-K<ss.length*K:=by simp only [List.length_cons,Nat.succ_mul] at hj;omega
      rw [slot,if_neg lo,List.getElem_append_right (len.trans_le (Nat.le_of_not_gt lo))]
      simpa only [len] using ih (j-K) h

theorem slots_row (K : ℕ) (f : Section→Chunk):
    (List.range (6*K)).map (slot K f sections)=row K f:=by
  change _=chunks K f sections
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,chunks_length];rfl
  · intro j hj hj';rw [List.getElem_map,List.getElem_range,chunks_index K f sections j (by simpa only [chunks_length] using hj')]

theorem tiles (n H : ℕ):List.range (n*H)=(List.range n).flatMap (fun i=>(List.range H).map (fun j=>i*H+j)):=by
  have h:=tiled_range 0 n H
  simp only [Nat.zero_add,List.range'_eq_map_range] at h
  simpa using h.symm

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output.slots_row
