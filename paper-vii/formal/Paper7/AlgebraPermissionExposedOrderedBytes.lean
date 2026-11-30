import Paper7.AlgebraPermissionExposedSubdivisionBytes
import Mathlib.Data.List.OfFn

/-! Split the genuine ordered subdivision file at its original row
boundary, and then at each actual incidence boundary. This identifies
the whole byte stream, including the zero-row and zero-edge cases. -/
namespace Paper7.PermissionExposedOrderedBytes
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedOrderedRows PermissionExposedOrderedPath
  PermissionExposedPathFields PermissionExposedInputFile PermissionExposedSubdivisionBytes
open scoped Classical
variable {V:Type} (F:CNF V) (id_:V≃Fin v) (p:Fin k→Fin 3)

theorem code_len:(code F id_ p).length=F.length+total F*k:=by
  simp only [code,rename,List.length_map,PermissionExposedOrderedPath.actual,ordered,List.length_ofFn]

theorem all_rows (w:ℕ):(code F id_ p).map (PermissionExposedInputFile.row w)=
    List.ofFn (oldBytes (k:=k) F id_ w)++
      (List.ofFn fun i:Fin (total F)=>List.ofFn fun j:Fin k=>newBytes F id_ p w ((numbering F).symm i) j).flatten:=by
  let S:=code F id_ p
  let get:=fun i:Fin (F.length+total F*k)=>PermissionExposedInputFile.row w (S[i.val]'(i.isLt.trans_eq (code_len F id_ p).symm))
  have as_:(code F id_ p).map (PermissionExposedInputFile.row w)=List.ofFn get:=by
    apply List.ext_getElem
    · rw [List.length_map,List.length_ofFn,code_len]
    · intro i hi hj;rw [List.getElem_ofFn,List.getElem_map]
  rw [as_,List.ofFn_add,List.ofFn_mul]
  congr 1
  · apply congrArg List.ofFn;funext c
    change PermissionExposedInputFile.row w (S[c.val]'_)=_
    exact old_fields F id_ p w c
  · apply congrArg List.flatten;apply congrArg List.ofFn;funext i
    apply congrArg List.ofFn;funext j
    let e:=(numbering F).symm i
    have loc:(key F id_ p (.inr (e,j))).val=F.length+(i.val*k+j.val):=by
      change ((rowIds F k) (.inr (e,j))).val=_
      rw [record_address,show numbering F e=i from (numbering F).apply_symm_apply i,Nat.mul_comm];omega
    change PermissionExposedInputFile.row w (S[F.length+(i.val*k+j.val)]'_) =_
    calc PermissionExposedInputFile.row w (S[F.length+(i.val*k+j.val)]'_)=PermissionExposedInputFile.row w (S[key F id_ p (.inr (e,j))]):=by simp only [Fin.getElem_fin,loc]
         _=_:=link_fields F id_ p w e j

theorem tape_eq {α:Type} (b:ℕ→List α) (n:ℕ):
    (List.range n).flatMap b=(List.ofFn fun i:Fin n=>b i).flatten:=by
  have inds:List.range n=List.ofFn (fun j:Fin n=>j.val):=by
    apply List.ext_getElem (by simp);intro i hi hj;simp
  rw [inds,List.flatMap_def,List.map_ofFn];rfl

theorem cast_row {s u:ℕ} (C:Clause (Fin s)) (w:ℕ):
    PermissionExposedInputFile.row w (C.map (fun p=>(Fin.castAdd u p.1,p.2)))=PermissionExposedInputFile.row w C:=by
  simp only [PermissionExposedInputFile.row,PermissionFileAddress.row,List.length_map,lits_eq,List.flatMap_map,ptr]
  rfl
theorem pad_bytes {s:ℕ} (G:CNF (Fin s)) (u w:ℕ):clauses w (PermissionExposedNamedFile.padded G u)=
    clauses w G++clauses w (PermissionExposedNamedFile.tail_ s u):=by
  simp only [PermissionExposedNamedFile.padded,rows_eq,List.flatMap_append,rename,List.flatMap_map,cast_row]
#print axioms all_rows
#print axioms pad_bytes
end Paper7.PermissionExposedOrderedBytes
