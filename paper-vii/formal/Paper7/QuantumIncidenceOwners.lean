import Paper7.QuantumActiveWires
import Paper7.AlgebraNativeNetwork

/-! Each numbered edge has an actual source and destination tensor.
Compute the first index with a positive hit; the port inventory proves
that there is exactly one and rules out double incidences. -/
noncomputable section
namespace Paper7.QuantumNetwork
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit
open scoped Classical BigOperators
theorem indices (g:List Tensor) (f:Tensor→ℕ): (∑i:Fin g.length,f g[i.val])=hits f g:=by
  rw [←List.sum_ofFn,List.ofFn_getElem_eq_map];rfl
theorem unique_row {N:ℕ} (f:Fin N→ℕ) (h:(∑i,f i)=1):∃!i,0<f i:=by
  obtain ⟨i,hi⟩:∃i,0<f i:=by
    by_contra! no
    have z:(∑i,f i)=0:=Finset.sum_eq_zero (fun j _=>Nat.eq_zero_of_le_zero (no j))
    omega
  refine ⟨i,hi,?_⟩;intro j hj;by_contra ne
  have E:=Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have inc:=Finset.single_le_sum (fun k (_:k∈Finset.univ.erase i)=>Nat.zero_le (f k)) (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ j⟩)
  omega
def first {N:ℕ} (f:Fin N→ℕ) (h:(∑i,f i)=1):Fin N:=
  (Finset.univ.filter (fun i=>0<f i)).min' (by obtain ⟨i,hi,_⟩:=unique_row f h;exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
theorem first_pos {N:ℕ} (f:Fin N→ℕ) (h:(∑i,f i)=1):0<f (first f h):=by
  have mem:first f h∈Finset.univ.filter (fun i=>0<f i):=Finset.min'_mem _ _
  exact (Finset.mem_filter.mp mem).2
theorem owns {N:ℕ} (f:Fin N→ℕ) (h:(∑i,f i)=1) (i:Fin N) (p:0<f i):first f h=i:=by
  obtain ⟨j,hj,u⟩:=unique_row f h
  have ok:=first_pos f h
  exact (u _ ok).trans (u _ p).symm
def half (left:Bool) (p:ℕ) (t:Tensor):ℕ:=if left then gateCount p t else segmentCount p t
def list_ (gs:List (Gate n)) (x y:Basis n):=compile gs 0 (start x) y
theorem total_hits (gs:List (Gate n)) (x y:Basis n) (e:Fin (4*stages gs)) (left:Bool):
    (∑i:Fin (list_ gs x y).length,half left e.val (list_ gs x y)[i.val])=1:=by
  rw [indices];have h:=original gs x y e.val
  have lt:e.val<4*doubles gs:=stages_eq gs ▸ e.isLt
  cases left
  · exact h.2.trans (h.1.trans (if_pos lt))
  · exact h.1.trans (if_pos lt)
def endpoint (gs:List (Gate n)) (x y:Basis n) (left:Bool) (e:Fin (4*stages gs)):Fin (list_ gs x y).length:=
  first (fun i=>half left e.val (list_ gs x y)[i.val]) (total_hits gs x y e left)
theorem located (gs:List (Gate n)) (x y:Basis n) (left:Bool) (e:Fin (4*stages gs)) (i:Fin (list_ gs x y).length):
    endpoint gs x y left e=i ↔ 0<half left e.val (list_ gs x y)[i.val]:=by
  constructor
  · rintro rfl;exact first_pos (fun j:Fin (list_ gs x y).length=>half left e.val (list_ gs x y)[j.val]) _
  · exact owns (fun j:Fin (list_ gs x y).length=>half left e.val (list_ gs x y)[j.val]) _ i
#print axioms located
end Paper7.QuantumNetwork
end
