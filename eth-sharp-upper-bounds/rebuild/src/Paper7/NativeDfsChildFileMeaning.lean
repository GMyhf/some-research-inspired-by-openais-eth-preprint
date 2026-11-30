import Paper7.NativeDfsChildRows
import Paper7.NativeDfsChildGraph
import Mathlib.Data.List.OfFn

/-! The two ordered streams are exactly the parser's entire raw
bipartite input. Even when both ends have the same chosen group, its
two physically distinct child edges are emitted in the prescribed order. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Scan
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphLabels NativeGraphTrial NativeMoment

theorem cells (l:List A) (f:A→List Bool):l.flatMap f=(List.ofFn (fun j:Fin l.length=>f (l.get j))).flatten:=by
  rw [List.ofFn_comp' l.get f,List.ofFn_get,List.flatMap_def]

theorem region (n:ℕ) (f:ℕ→List Bool):blocks n f=(List.ofFn (fun i:Fin n=>f i.val)).flatten:=by
  change (List.range n).flatMap f=_
  rw [←List.map_coe_finRange n,List.flatMap_map,cells]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  · intro j h h';simp

variable {E V B a:ℕ} (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64)
noncomputable def childBytes:List Bool:=
  rawEdges (leftID x y (rowGroup x y D) (colGroup x y D) G)
    (rightID x y (rowGroup x y D) (colGroup x y D) G (placement (graphTag x y a))) (fun _=>false) (fun _=>false)

theorem rows_ordered:
    (slots (mask x y D G false)).flatMap (sideBytes x y D G false)++
        (slots (mask x y D G true)).flatMap (sideBytes x y D G true)=childBytes x y D G:=by
  let l:=rowGroup x y D;let r:=colGroup x y D;let n:=halfNumber x y l r G;let tag:=graphTag x y a
  let left_:=leftID x y l r G;let right_:=rightID x y l r G (placement tag)
  let record_:Fin (childE x y l r G)→List Bool:=fun i=>edgeRow (endpoints left_ right_) (fun _=>false) (fun _=>false) i.val
  have at_ (s:Bool) (i:Fin E) (on_:mask x y D G s i=true):
      record_ (n (namedHalf x y D G s i on_))=sideBytes x y D G s i:=by
    let h:=namedHalf x y D G s i on_;let e:=n h
    have t:halfEdge h=i:=by cases s <;>rfl
    have z:n.symm e=h:=n.symm_apply_apply h
    have old_: (left_ e).val=oldIndex s x y D G i:=
      (congrArg (fun h=> (oldNumber l r G (halfOwner x y l r G h)).val) z).trans (old_name x y D G s i on_).symm
    have new_: right_ e=(placement tag i).1:=
      (congrArg (fun h=>(placement tag (halfEdge h)).1) z).trans (congrArg (fun i=>(placement tag i).1) t)
    change edgeRow (endpoints left_ right_) (fun _=>false) (fun _=>false) e.val=_
    simp only [edgeRow,edgeIndex,dif_pos e.isLt,Bool.false_eq_true,if_false,if_true,bitAt]
    change CircuitEncoding.Code.field _ (left_ e).val++(CircuitEncoding.Code.field _ (right_ e).val++[false,false])=_
    rw [old_,new_];rfl
  have pieces:childBytes x y D G=(List.ofFn record_).flatten:=region _ _
  rw [pieces];change _=(List.ofFn (n:=amount (l∘x) G+amount (r∘y) G) record_).flatten
  rw [List.ofFn_add,List.flatten_append,cells,cells]
  apply congrArg₂ List.append <;> apply congrArg List.flatten
  · apply congrArg List.ofFn;funext j
    let p:={e:Fin E//l (x e)=G};let i:p:=(number (l∘x) G).symm j
    have on_:mask x y D G false i.val=true:=by change decide (l (x i.val)=G)=true;exact decide_eq_true i.property
    have where_:n (namedHalf x y D G false i.val on_)=Fin.castAdd (amount (r∘y) G) j:=
      congrArg (Fin.castAdd _) ((number (l∘x) G).apply_symm_apply j)
    exact (at_ false i.val on_).symm.trans (congrArg record_ where_)
  · apply congrArg List.ofFn;funext j
    let p:={e:Fin E//r (y e)=G};let i:p:=(number (r∘y) G).symm j
    have on_:mask x y D G true i.val=true:=by change decide (r (y i.val)=G)=true;exact decide_eq_true i.property
    have where_:n (namedHalf x y D G true i.val on_)=Fin.natAdd (amount (l∘x) G) j:=
      congrArg (Fin.natAdd _) ((number (r∘y) G).apply_symm_apply j)
    exact (at_ true i.val on_).symm.trans (congrArg record_ where_)
end Paper7.NativeDfsNetwork.Scan
#print axioms Paper7.NativeDfsNetwork.Scan.rows_ordered
