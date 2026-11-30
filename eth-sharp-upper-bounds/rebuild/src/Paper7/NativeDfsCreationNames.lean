import Paper7.NativeDfsCreationFile
import Paper7.NativeHermiteMeshRecords

/-! Identify every link printed by the graph chooser with the exact
parent vertex or new packet. All pointer sizes are bounded in terms
of the original graph, including empty packet slots. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Directory.Creation
open NativePhysicalSlots NativePhysicalSlots.Packing NativeGraphLabels NativeGraphTrial NativeGraphMeasure
open NativeMoment NativeHermiteMachine.Mesh NativeDfsNetwork.Scan

def refs (r:Fin V→Fin 64) (c:Fin H→Fin 64) (g:Fin 64) (j:ℕ):Ref:=
  if h:j<childV r c g then (false,(parentID r c g ((oldNumber r c g).symm ⟨j,h⟩)).val)
  else (true,j-childV r c g)

theorem rows_named (w:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin H) (D:Fin a) (g:Fin 64):
    let r:=rowGroup x y D;let c:=colGroup x y D;let p:=packets (graphTag x y a)
    rowsOf w (childV r c g+p) (refs r c g)=directory w x y D g:=by
  let r:=rowGroup x y D;let c:=colGroup x y D;let n:=childV r c g
  let p:=packets (graphTag x y a);let f:=refs r c g
  change blocks (n+p) (fun i=>reference (f i).1 w (f i).2)=oldFile w x y D g++packetFile w p
  rw [blocks_split,ordered]
  apply congrArg₂ List.append
  · rw [blocks,List.flatMap_def];congr 1
    apply List.ext_getElem
    · simp only [List.length_map,List.length_range,List.length_ofFn];rfl
    · intro j hj hk
      have inside:j<childV r c g:=by simpa only [List.length_ofFn] using hk
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      simp only [f,refs,dif_pos inside];rfl
  · apply blocks_ext;intro i _
    have out:¬n+i<childV r c g:=by change ¬n+i<n;omega
    simp only [f,refs,dif_neg out,show n+i-childV r c g=i by change n+i-n=i;omega]

def originWidth (rootV rootE:ℕ):ℕ:=charge rootV rootE+1

theorem sizes_in_root (x:Fin E→Fin V) (y:Fin E→Fin H) (D:Fin a) (g:Fin 64)
    (room:charge (V+H) E≤charge rootV rootE) (bound:packets (graphTag x y a)≤3*E):
    let r:=rowGroup x y D;let c:=colGroup x y D;let n:=childV r c g
    ∀i<n+packets (graphTag x y a),(refs r c g i).2<sum_ E V H a ∧
      (refs r c g i).2<2^(originWidth rootV rootE) ∧
      ((refs r c g i).1=false→(refs r c g i).2<V+H):=by
  let r:=rowGroup x y D;let c:=colGroup x y D;let n:=childV r c g
  change ∀i<n+packets (graphTag x y a),(refs r c g i).2<sum_ E V H a ∧
    (refs r c g i).2<2^(originWidth rootV rootE) ∧ ((refs r c g i).1=false→(refs r c g i).2<V+H)
  intro i hi
  have np:V+H≤charge rootV rootE:=by unfold charge at *;omega
  have ep:3*E≤charge rootV rootE:=by unfold charge at *;omega
  have exp:charge rootV rootE<2^(originWidth rootV rootE):=
    (Nat.lt_succ_self _).trans Nat.lt_two_pow_self
  have padded:=Nat.mul_le_mul_left E (by omega:2≤V+H+2)
  by_cases inside:i<childV r c g
  · let j:=parentID r c g ((oldNumber r c g).symm ⟨i,inside⟩)
    have jsmall:=j.isLt
    simp only [refs,dif_pos inside]
    change j.val<sum_ E V H a ∧ j.val<2^(originWidth rootV rootE) ∧ (True→j.val<V+H)
    exact ⟨by unfold sum_;omega,jsmall.trans (np.trans_lt exp),fun _=>jsmall⟩
  · simp only [refs,dif_neg inside]
    have small:i-childV r c g<packets (graphTag x y a):=by change i<childV r c g+_ at hi;omega
    refine ⟨by unfold sum_;omega,(small.trans_le bound).trans (ep.trans_lt exp),?_⟩
    intro h;cases h

end Paper7.NativeDfsNetwork.Directory.Creation
#print axioms Paper7.NativeDfsNetwork.Directory.Creation.rows_named
#print axioms Paper7.NativeDfsNetwork.Directory.Creation.sizes_in_root
