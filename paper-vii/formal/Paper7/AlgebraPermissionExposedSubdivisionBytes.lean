import Paper7.AlgebraPermissionExposedPathFields
import Paper7.AlgebraPermissionExposedPositiveSerializer

/-! Each chronological subdivision row has an explicit byte string in
the enlarged signed CNF. Original occurrences keep their source sign;
fresh pointers, private path ports and positive terminal fillers are
numbered in the original order. -/
namespace Paper7.PermissionExposedSubdivisionBytes
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedOrderedPath
  PermissionExposedPathFields PermissionExposedUsed PermissionExposedCompactRank
  PermissionExposedInputFile CircuitEncoding.Code
open scoped Classical

def literal_ (B x:ℕ) (s:Bool):List Bool:=s::field B x
def unary_ (i:ℕ):=List.replicate i true++[false]
def two (B a b:ℕ) (t:Fin 3):=unary_ 2++literal_ B a (!(PermissionClauseTransfer.forbidden t).1)++
  literal_ B b (!(PermissionClauseTransfer.forbidden t).2)
def last_ (v old i k:ℕ):=if k=0 then old else v+(k-1)+k*i
def left_ (v old i k j:ℕ):=if j=0 then old else v+(j-1)+k*i
def right_ (v i k j:ℕ):=v+j+k*i

variable {V:Type} {v k:ℕ} (F:CNF V) (id_:V≃Fin v) (p:Fin k→Fin 3)
def oldBytes (B:ℕ) (c:Fin F.length):=unary_ F[c].length++
  (List.ofFn fun j:Fin F[c].length=>literal_ B
    (last_ v (id_ (owner F ⟨c,j⟩)).val (numbering F ⟨c,j⟩).val k) F[c][j].2).flatten
def newBytes (B:ℕ) (e:Position F) (j:Fin k):=let i:=(numbering F e).val
  two B (left_ v (id_ (owner F e)).val i k j.val) (right_ v i k j.val) (p j)

theorem old_fields (B:ℕ) (c:Fin F.length):
    PermissionExposedInputFile.row B ((code F id_ p)[key F id_ p (.inl c)])=oldBytes (k:=k) F id_ B c:=by
  rw [old_row]
  simp only [PermissionExposedInputFile.row,PermissionFileAddress.row,lits_eq,List.length_ofFn,
    List.flatMap_def,List.map_ofFn,Function.comp_def,ptr,oldBytes,unary_,literal_]
  congr 2;apply congrArg List.ofFn;funext j
  rw [endpoint];rfl

theorem link_fields (B:ℕ) (e:Position F) (j:Fin k):
    PermissionExposedInputFile.row B ((code F id_ p)[key F id_ p (.inr (e,j))])=newBytes F id_ p B e j:=by
  rw [binary_row]
  simp only [PermissionExposedInputFile.row,PermissionFileAddress.row,literals,List.length_cons,List.length_nil,
    List.append_nil,newBytes,two,literal_,unary_,endpoint,variable_address,left_,right_,
    PermissionExposedPathFields.address,List.append_assoc,List.cons_append]
  rfl

theorem old_target {n:ℕ} (G:CNF (Fin n)) (e:Position G) (num:ℕ):
    last_ (Fintype.card (Used G)) (ids G (owner (trimmed G) (places G e))).val
      (numbering (trimmed G) (places G e)).val num=
    last_ (Fintype.card (Used G)) (rank (live G) (owner G e).val) (numbering G e).val num:=by
  have equiv_:=congrArg Prod.fst (PermissionExposedUsed.literal G e)
  change owner (trimmed G) (places G e)=tag G e at equiv_
  rw [equiv_,PermissionExposedCompactRank.address,original_rank]

#print axioms old_fields
#print axioms link_fields
#print axioms old_target
end Paper7.PermissionExposedSubdivisionBytes
