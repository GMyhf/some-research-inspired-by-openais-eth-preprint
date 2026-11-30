import Paper7.NativePhysicalSlots
import Paper7.AlgebraPermissionExposedCompactRank

/-! Identify the physical one-hot prefix counter with the correct
increasing ordinal of every occupied original slot. -/
namespace Paper7.NativePhysicalSlots
open PermissionExposedCompactRank

def extendFlags (f:Fin n→Bool) (i:ℕ):Bool:=if h:i<n then f ⟨i,h⟩ else false

theorem values (f:Fin n→Bool):(slots f).map Fin.val=(List.range n).filter (extendFlags f):=by
  rw [←List.map_coe_finRange n];unfold slots
  have walk (l:List (Fin n)):(l.filter f).map Fin.val=(l.map Fin.val).filter (extendFlags f):=by
    induction l with
    | nil=>rfl
    | cons x l ih=>simp only [List.filter_cons,List.map_cons,extendFlags,dif_pos x.isLt];cases f x <;> simp [ih]
  exact walk _

theorem cardinal (f:ℕ→Bool) (t:ℕ):((List.range t).filter f).length=rank f t:=by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [List.range_succ,List.filter_append,List.length_append,ih,step];cases h:f t <;>simp [h]

theorem rank_counted (f:Fin n→Bool):rank (extendFlags f) n=(slots f).length:=by
  rw [←cardinal,←values,List.length_map]

theorem rank_ordinal (f:Fin n→Bool) (j:Fin (slots f).length):
    rank (extendFlags f) (physical f j).val=j.val:=by
  let flags:=extendFlags f;let x:=(physical f j).val;let ls:=(slots f).map Fin.val
  have real:x<n:=(physical f j).isLt
  have on_:flags x=true:=by unfold flags x extendFlags;rw [dif_pos (physical f j).isLt];exact occupied f j
  have id_:ls.idxOf x=j.val:=by
    have unique:ls.Nodup:=((List.nodup_finRange n).filter f).map Fin.val_injective
    have h:=List.idxOf_getElem unique j.val (by simpa only [ls,List.length_map] using j.isLt)
    simpa only [ls,List.getElem_map,physical,x,Fin.getElem_fin] using h
  have no:x∉(List.range x).filter flags:=fun h=>(Nat.lt_irrefl x) (List.mem_range.mp (List.mem_filter.mp h).1)
  have split:List.range n=List.range x++x::(List.range (n-(x+1))).map (x+1+·):=by
    calc List.range n=List.range ((x+1)+(n-(x+1))):=congrArg List.range (by omega)
         _=List.range (x+1)++(List.range (n-(x+1))).map (x+1+·):=List.range_add
         _=_:=by rw [List.range_succ,List.append_assoc];rfl
  have con:ls=(List.range x).filter flags++x::(((List.range (n-(x+1))).map (x+1+·)).filter flags):=by
    rw [show ls=(List.range n).filter flags from values f,split,List.filter_append,List.filter_cons_of_pos on_]
  rw [con,List.idxOf_append_of_notMem no,List.idxOf_cons_self,Nat.add_zero,cardinal] at id_
  exact id_

end Paper7.NativePhysicalSlots
#print axioms Paper7.NativePhysicalSlots.rank_ordinal
