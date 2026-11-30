import Paper7.GlobalParityFinalIncidences
import Paper7.GlobalParitySecondTargets

/-! The economical second clone follows chronological source incidences.
Its public next-copy target is invariant under repainting any literals,
including singleton and absent fibres. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.PermissionIncidences
open DefinitionalCNF OrdinaryPermissions CNFCloning PermissionDiagonalOrder
open GlobalParityChronologicalRanks GlobalParitySecondTargets
open scoped Classical
variable {V : Type}

def names (F : CNF V) : List V := F.flatten.map Prod.fst

theorem names_eq {F G : CNF V} (same : incidences F=incidences G) : names F=names G := by
  simpa only [names,List.map_flatten,incidences] using congrArg List.flatten same

theorem extent (F : CNF V) : (names F).length=total F := by
  rw [names,List.length_map,GlobalParityFlattenPositions.len]

theorem at_ (F : CNF V) (i : Fin (total F)) :
    (names F)[i.val]?=some (owner F ((numbering F).symm i)) := by
  rw [names,GlobalParityFlattenPositions.all_ F,List.map_ofFn,List.getElem?_ofFn,dif_pos i.isLt]
  rfl

theorem width {F G : CNF V} (same : incidences F=incidences G) : total F=total G :=
  (extent F).symm.trans ((congrArg List.length (names_eq same)).trans (extent G))

theorem owner_eq {F G : CNF V} (same : incidences F=incidences G)
    (i : Fin (total F)) (j : Fin (total G)) (h : i.val=j.val) :
    owner F ((numbering F).symm i)=owner G ((numbering G).symm j) := by
  apply Option.some.inj
  rw [←at_ F i,←at_ G j,names_eq same,h]

variable [DecidableEq V]

theorem flag_eq {F G : CNF V} (same : incidences F=incidences G) (v : V) : flag F v=flag G v := by
  funext i
  by_cases h : i<total F
  · have k : i<total G := (width same) ▸ h
    rw [flag,flag,dif_pos h,dif_pos k,owner_eq same ⟨i,h⟩ ⟨i,k⟩ rfl]
  · have k : ¬i<total G := (width same) ▸ h
    rw [flag,flag,dif_neg h,dif_neg k]

theorem count_eq {F G : CNF V} (same : incidences F=incidences G) (v : V) : count F v=count G v := by
  rw [count_ F,count_ G,flag_eq same v,width same]

theorem dest_eq {F G : CNF V} (same : incidences F=incidences G) (v : V) (j : ℕ) : dest F v j=dest G v j := by
  rw [dest,dest,count_eq same v,flag_eq same v,width same]

theorem row_eq {F G : CNF V} (same : incidences F=incidences G)
    (i : Fin (total F)) (j : Fin (total G)) (h : i.val=j.val) : occ F i=occ G j := by
  let v := owner G ((numbering G).symm j)
  have owner_ : owner F ((numbering F).symm i)=v := owner_eq same i j h
  simp only [occ,owner_,count_eq same v,dest_eq same v,flag_eq same v,h,v]

theorem links {F G : CNF V} (same : incidences F=incidences G) :
    (List.ofFn (occ F)).flatten=(List.ofFn (occ G)).flatten := by
  apply congrArg List.flatten
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using width same
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_ofFn]
    exact row_eq same _ _ rfl

end Paper7.OrdinaryMenuPublic.PermissionIncidences
#print axioms Paper7.OrdinaryMenuPublic.PermissionIncidences.links
