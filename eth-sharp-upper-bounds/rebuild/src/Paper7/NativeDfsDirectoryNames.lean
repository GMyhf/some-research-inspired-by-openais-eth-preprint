import Paper7.NativeDfsOwnerDirectory

/-! The actual row selected by the compressed child vertex number
points back to that very parent vertex, in the public vertex order.
New packet rows retain the physical creation packet index. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Directory
open NativePhysicalSlots NativeDfsNetwork.Scan PermissionExposedCompactRank NativeGraphTrial
open NativePhysicalSlots.Packing NativeGraphLabels

def parentID (r:Fin V→Fin 64) (c:Fin B→Fin 64) (g:Fin 64)
    (p:{i:Fin V//r i=g}⊕{i:Fin B//c i=g}):Fin (V+B):=
  ⟨key r c g p,by cases p with
     | inl i=>change i.val.val<V+B;have:=i.val.isLt;omega
     | inr i=>change V+i.val.val<V+B;exact Nat.add_lt_add_left i.val.isLt V⟩

theorem chosen (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64)
    (p:{i:Fin V//rowGroup x y D i=G}⊕{i:Fin B//colGroup x y D i=G}):
    inherited x y D G (parentID _ _ G p)=true:=by
  cases p with
  | inl i=>
    change joined _ _ i.val.val=true
    simp only [joined,if_pos i.val.isLt,extendFlags,dif_pos i.val.isLt,flag,decide_eq_true_eq];exact i.property
  | inr i=>
    change joined _ _ (V+i.val.val)=true
    simp only [joined,if_neg (by omega : ¬V+i.val.val<V),Nat.add_sub_cancel_left,extendFlags,dif_pos i.val.isLt,flag,decide_eq_true_eq]
    exact i.property

theorem lengths (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64):
    (slots (inherited x y D G)).length=childV (rowGroup x y D) (colGroup x y D) G:=by
  rw [←rank_counted]
  apply (NativeGraphTrial.rank_congr _ _ _ ?_).trans (total_rank _ _)
  intro i hi;simp only [extendFlags,dif_pos hi,inherited];rfl

theorem old_entry (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64)
    (s:Fin (childV (rowGroup x y D) (colGroup x y D) G)):
    let p:=(oldNumber (rowGroup x y D) (colGroup x y D) G).symm s
    physical (inherited x y D G) (Fin.cast (lengths x y D G).symm s)=parentID _ _ G p:=by
  let r:=rowGroup x y D;let c:=colGroup x y D;let f:=inherited x y D G
  let p:=(oldNumber r c G).symm s;let u:=parentID r c G p
  have hit:f u=true:=chosen x y D G p
  let j:=ordinal f u hit
  have place:physical f j=u:=occupied_ordinal .. 
  have rank_:rank (extendFlags f) u.val=rank (joined (flag r G) (flag c G)) u.val:=by
    apply NativeGraphTrial.rank_congr;intro i hi
    have inside:i<V+B:=hi.trans u.isLt
    simp only [extendFlags,dif_pos inside];rfl
  have eq:j.val=s.val:=calc
    j.val=rank (extendFlags f) (physical f j).val:=(rank_ordinal ..).symm
    _=rank (extendFlags f) u.val:=by rw [place]
    _=rank (joined (flag r G) (flag c G)) u.val:=rank_
    _=(oldNumber r c G p).val:=rank_old r c G p
    _=s.val:=congrArg Fin.val ((oldNumber r c G).apply_symm_apply s)
  exact (congrArg (physical f) (show Fin.cast (lengths x y D G).symm s=j from Fin.ext eq.symm)).trans place

theorem ordered (w:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64):
    let r:=rowGroup x y D;let c:=colGroup x y D
    oldFile w x y D G=(List.ofFn (fun s:Fin (childV r c G)=>
      reference false w (parentID r c G ((oldNumber r c G).symm s)).val)).flatten:=by
  have l:=lengths x y D G
  rw [oldFile,List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp [l]
  · intro j hj hk
    simp only [List.getElem_map,List.getElem_ofFn]
    have v:=old_entry x y D G ⟨j,by simpa only [List.length_ofFn] using hk⟩
    exact congrArg (fun i:Fin (V+B)=>reference false w i.val) v
end Paper7.NativeDfsNetwork.Directory
#print axioms Paper7.NativeDfsNetwork.Directory.ordered
