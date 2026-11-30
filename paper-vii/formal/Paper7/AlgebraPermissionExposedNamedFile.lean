import Paper7.AlgebraPermissionExposedOrderedPath
import Paper7.AlgebraPermissionExposedFile
import Paper7.AlgebraPermissionIndexedFile

/-! The positive singleton filling rows have a literal compact file
independent of any enumeration choice for their abstract pin type.
Naming each pin in its row order gives the consecutive true pointers
s,s+1,... after the original variable range. -/
namespace Paper7.PermissionExposedNamedFile
open DefinitionalCNF PermissionIndexedFile
open scoped Classical

def tail_ (s u:ℕ):CNF (Fin (s+u)):=List.ofFn fun j:Fin u=>[(Fin.natAdd s j,true)]
def padded (G:CNF (Fin s)) (u:ℕ):CNF (Fin (s+u)):=rename (Fin.castAdd u) G++tail_ s u
noncomputable def names {V U:Type} [Fintype U] (ids:V≃Fin s):(V⊕U)≃Fin (s+Fintype.card U):=
  (ids.sumCongr (Fintype.equivFin U)).trans finSumFinEquiv

theorem actual {V U:Type} [Fintype U] (ids:V≃Fin s) (G:CNF V):
    rename (names (U:=U) ids) (PermissionExposedFile.file G (fun _:U=>true))=
      padded (rename ids G) (Fintype.card U):=by
  simp only [PermissionExposedFile.file,padded,rename,List.map_append,List.map_map,Function.comp_def]
  congr 1
  rw [PermissionExposedFile.singles,List.map_ofFn]
  apply congrArg List.ofFn;funext j
  simp only [Function.comp_apply,List.map_cons,List.map_nil,names,Equiv.trans_apply,Equiv.sumCongr_apply,
      Sum.map_inr,Equiv.apply_symm_apply,finSumFinEquiv_apply_right]

theorem size (G:CNF (Fin s)) (u:ℕ):
    (padded G u).length=G.length+u ∧ OrdinaryPermissions.lengthSum (padded G u)=OrdinaryPermissions.lengthSum G+u:=by
  constructor
  · simp only [padded,rename,List.length_append,List.length_map,tail_,List.length_ofFn]
  · simp only [OrdinaryPermissions.lengthSum,padded,rename,List.map_append,List.sum_append,List.map_map,
      Function.comp_def,List.length_map,tail_,List.map_ofFn,List.sum_ofFn,List.length_cons,List.length_nil]
    simp

theorem pointer (G:CNF (Fin s)) (j:Fin u):
    (padded G u)[G.length+j.val]'(by rw [(size G u).1];omega)=[(Fin.natAdd s j,true)]:=by
  let H:=rename (Fin.castAdd u) G
  have eq:H.length=G.length:=by simp only [H,rename,List.length_map]
  change (H++tail_ s u)[G.length+j.val]'_=[(Fin.natAdd s j,true)]
  rw [List.getElem_append_right (by omega:H.length≤G.length+j.val)]
  simp only [eq,Nat.add_sub_cancel_left,tail_,List.getElem_ofFn]

#print axioms actual
#print axioms pointer
end Paper7.PermissionExposedNamedFile
