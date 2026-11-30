import Paper7.NativeDfsLeafPorts
import Paper7.AlgebraNativeNetwork
import Paper7.CircuitBlocksLocalVerdict

/-! Multiplying the values requested by the physical leaf scan, then
adding once per binary mask, computes the original tensor contraction.
Empty port words, parallel edges and isolated vertices are included. -/
noncomputable section
namespace Paper7.NativeDfsLeaf
open NativeDfsNetwork.PortWords NativePhysicalSlots CircuitBlocks.Boundary.BlockEntry
open scoped BigOperators

def portTable (x:Fin E→Fin V) (v:Fin V) (b:({e:Fin E//x e=v}→Bool)):List Bool:=
  List.ofFn (fun j=>b (edgeAt x v j))

theorem port_table (x:Fin E→Fin V) (v:Fin V) (σ:Fin E→Bool):portTable x v (fun e=>σ e.val)=word x v σ:=by
  change List.ofFn (fun j=>σ ((slots (incidents x v)).get j))=(slots (incidents x v)).map σ
  apply List.ext_getElem <;>simp

def rowEntry (x:Fin E→Fin V) (y:Fin E→Fin H) (left:Fin V→List Bool→R) (right:Fin H→List Bool→R)
    (σ:Fin E→Bool) (i:Fin (V+H)):R:=
  Fin.addCases (fun j=>left j (selected false x y j.val σ)) (fun j=>right j (selected true x y j.val σ)) i

def fromPorts (x:Fin E→Fin V) (y:Fin E→Fin H) (left:Fin V→List Bool→R) (right:Fin H→List Bool→R):NativeNetwork.Net R:=
  NativeNetwork.ofTables x y (fun v p=>left v (portTable x v p)) (fun v p=>right v (portTable y v p))

theorem mask_product {R:Type} [CommRing R] (x:Fin E→Fin V) (y:Fin E→Fin H)
    (l:Fin V→List Bool→R) (r:Fin H→List Bool→R) (σ:Fin E→Bool):
    (∏ i,rowEntry x y l r σ i)=(∏j:Fin V,(fromPorts x y l r).lval j σ)*∏j:Fin H,(fromPorts x y l r).rval j σ:=by
  rw [Fin.prod_univ_add]
  apply congrArg₂ (·*·)
  · apply Finset.prod_congr rfl;intro i _
    change Fin.addCases _ _ (Fin.castAdd H i)=l i (portTable x i (fun e=>σ e.val))
    rw [Fin.addCases_left,left_ports,port_table]
  · apply Finset.prod_congr rfl;intro i _
    change Fin.addCases _ _ (Fin.natAdd V i)=r i (portTable y i (fun e=>σ e.val))
    rw [Fin.addCases_right,right_ports,port_table]

theorem all_masks {R:Type} [CommRing R] (x:Fin E→Fin V) (y:Fin E→Fin H) (l:Fin V→List Bool→R) (r:Fin H→List Bool→R):
    (∑h∈Finset.range (2^E),∏i,rowEntry x y l r (digits E h) i)=NativeNetwork.contraction (fromPorts x y l r):=by
  let value:=fun σ:Fin E→Bool=>∏i,rowEntry x y l r σ i
  change (∑h∈Finset.range (2^E),value (digits E h))=_
  rw [←Fin.sum_univ_eq_sum_range (fun h=>value (digits E h))]
  change (∑i:Fin (2^E),value (digitOrder E i))=_
  rw [(digitOrder E).sum_comp,NativeNetwork.contraction]
  apply Finset.sum_congr
  · ext σ;simp only [Finset.mem_univ]
  · intro σ _;exact mask_product x y l r σ

end Paper7.NativeDfsLeaf
#print axioms Paper7.NativeDfsLeaf.all_masks
