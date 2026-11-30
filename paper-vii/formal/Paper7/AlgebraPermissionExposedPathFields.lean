import Paper7.AlgebraPermissionExposedNamedFile
import Paper7.AlgebraPermissionExposedSourceOrdinal
import Paper7.AlgebraPermissionExposedCompactRank

/-! Addresses in the exact row-major subdivision file. Both the
retained original rows and every two-literal transfer row retain the
actual signed literal records. The formulas use the original
occurrence ordinal, with a separate zero-length-path case. -/
namespace Paper7.PermissionExposedPathFields
open DefinitionalCNF CNFCloning PermissionExposedOrderedRows PermissionExposedOrderedPath
  PermissionClauseSubdivision PermissionExposedUsed PermissionDiagonalOrder
open scoped Classical
variable {V:Type} (F:CNF V) (ids:V≃Fin v) {k:ℕ} (p:Fin k→Fin 3)

def code:CNF (Fin (v+total F*k)):=rename (varIds F ids k) (PermissionExposedOrderedPath.actual F p)
def key (z:Index F k):Fin (code F ids p).length:=
  ⟨(rowIds F k z).val,by simpa only [code,rename,List.length_map,PermissionExposedOrderedPath.actual,ordered,List.length_ofFn] using (rowIds F k z).isLt⟩
theorem row (z:Index F k):(code F ids p)[key F ids p z]=(clauseList F p z).map (fun x=>(varIds F ids k x.1,x.2)):=by
  let conv:=fun C:Clause (Var F k)=>C.map (fun x=>(varIds F ids k x.1,x.2))
  change ((PermissionExposedOrderedPath.actual F p).map conv)[(rowIds F k z).val]'_=conv (clauseList F p z)
  rw [List.getElem_map]
  exact congrArg conv (get (clauseList F p) (rowIds F k) z)

def address {v:ℕ} (old e t i:ℕ):ℕ:=if i=0 then old else v+(i-1)+t*e

theorem endpoint (e:Position F) (i:Fin (k+1)):
    (varIds F ids k (vertex F e i)).val=address (v:=v) (ids (owner F e)).val (numbering F e).val k i.val:=by
  induction i using Fin.cases with
  | zero=>rfl
  | succ j=>
    change (varIds F ids k (.inr (e,j))).val=address (v:=v) _ _ k (j.val+1)
    rw [variable_address,address,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]

theorem old_row (c:Fin F.length):
    (code F ids p)[key F ids p (.inl c)]=List.ofFn (fun j:Fin F[c].length=>
      (varIds F ids k (vertex F ⟨c,j⟩ (Fin.last k)),F[c][j].2)):=by
  rw [row];simp only [clauseList,renamed,List.map_ofFn,Function.comp_def]
theorem binary_row (e:Position F) (j:Fin k):
    (code F ids p)[key F ids p (.inr (e,j))]=
      [(varIds F ids k (vertex F e j.castSucc),!(PermissionClauseTransfer.forbidden (p j)).1),
       (varIds F ids k (.inr (e,j)),!(PermissionClauseTransfer.forbidden (p j)).2)]:=by
  rw [row];rfl

theorem original_rank {n:ℕ} (H:CNF (Fin n)) (e:Position H):
    (numbering (trimmed H) (places H e)).val=(numbering H e).val:=by
  rw [PermissionExposedSourceOrdinal.position,PermissionExposedSourceOrdinal.position]
  have prefix_ (j:ℕ):total ((trimmed H).take j)=total (H.take j):=by
    have erased:=congrArg (fun l:CNF (Fin n)=>total (l.take j)) (erase H)
    simpa only [rename,←List.map_take,total,List.map_map,Function.comp_def,List.length_map] using erased
  change total ((trimmed H).take e.1.val)+e.2.val=total (H.take e.1.val)+e.2.val
  rw [prefix_]

#print axioms old_row
#print axioms binary_row
#print axioms original_rank
end Paper7.PermissionExposedPathFields
