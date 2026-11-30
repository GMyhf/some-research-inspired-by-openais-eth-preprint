import Paper7.AlgebraPermissionIndexedFile

/-! The absolute bit address of every original sign depends only on
the public number of variables and ordered row lengths. It applies also
to empty clauses elsewhere and to unsatisfiable sign assignments. -/
namespace Paper7.PermissionFileAddress
open DefinitionalCNF CNFCloning PermissionIndexedFile CircuitEncoding.Code
variable {n:ℕ}
def cursor (B:ℕ):List ℕ→ℕ→ℕ→ℕ
  | [],_,_=>0
  | w::_,0,j=>w+1+j*(B+1)
  | w::ws,i+1,j=>1+w*(B+2)+cursor B ws i j

def address (n:ℕ)(widths:List ℕ)(i j:ℕ):ℕ:=
  let B:=PermissionIndexedFile.width n widths.length
  3*B+1+cursor B widths i j

theorem skip (a b:List Bool)(i:ℕ):(a++b)[a.length+i]?=b[i]?:=by
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem in_literals (B:ℕ)(c:Clause (Fin n))(j:Fin c.length)(s:List Bool):
    (literals B c++s)[j.val*(B+1)]?=some c[j].2:=by
  induction c with
  | nil=>exact j.elim0
  | cons h t ih=>
    refine Fin.cases ?_ (fun i=>?_) j
    · simp [literals]
    · let a:=h.2::field B h.1.val
      have eq:literals B (h::t)++s=a++(literals B t++s):=by simp [a,literals,List.append_assoc]
      have ix:i.succ.val*(B+1)=a.length+i.val*(B+1):=by simp only [Fin.val_succ,a,List.length_cons,field_length,Nat.succ_mul];omega
      rw [eq,ix,skip];exact ih i

def row (B:ℕ)(c:Clause (Fin n)):=List.replicate c.length true++[false]++literals B c
theorem row_size (B:ℕ)(c:Clause (Fin n)):(row B c).length=1+c.length*(B+2):=by
  simp only [row,List.length_append,List.length_replicate,List.length_cons,List.length_nil,literal_length];ring

theorem in_rows (B:ℕ)(F:CNF (Fin n))(i:Fin F.length)(j:Fin F[i].length)(s:List Bool):
    (clauses B F++s)[cursor B (F.map List.length) i.val j.val]?=some F[i][j].2:=by
  induction F with
  | nil=>exact i.elim0
  | cons c F ih=>
    revert j;refine Fin.cases ?_ (fun i=>?_) i
    · intro j
      let pre:=List.replicate c.length true++[false]
      have eq:clauses B (c::F)++s=pre++(literals B c++(clauses B F++s)):=by simp [pre,clauses,List.append_assoc]
      have addr:cursor B ((c::F).map List.length) 0 j.val=pre.length+j.val*(B+1):=by simp [cursor,pre]
      rw [Fin.val_zero,eq,addr,skip];exact in_literals B c j _
    · intro j
      have eq:clauses B (c::F)++s=row B c++(clauses B F++s):=by simp [clauses,row,List.append_assoc]
      have addr:cursor B ((c::F).map List.length) i.succ.val j.val=(row B c).length+cursor B (F.map List.length) i.val j.val:=by
        rw [row_size];rfl
      rw [eq,addr,skip];exact ih i j

theorem in_write (F:CNF (Fin n))(i:Fin F.length)(j:Fin F[i].length):
    (PermissionIndexedFile.write F)[address n (F.map List.length) i.val j.val]?=some F[i][j].2:=by
  let B:=PermissionIndexedFile.width n F.length
  let pre:=List.replicate B true++[false]++field B n++field B F.length
  have eq:PermissionIndexedFile.write F=pre++(clauses B F++[]):=by simp [PermissionIndexedFile.write,pre,B]
  have addr:address n (F.map List.length) i.val j.val=pre.length+cursor B (F.map List.length) i.val j.val:=by
    simp only [address,List.length_map,pre,List.length_append,List.length_replicate,List.length_cons,List.length_nil,field_length,B];omega
  rw [eq,addr,skip];exact in_rows B F i j []

variable {V:Type}[Fintype V]
theorem original (F:CNF V)(p:Position F):
    (file F)[address (Fintype.card V) (F.map List.length) p.1.val p.2.val]?=some F[p.1][p.2].2:=by
  let i:Fin (numbered F).length:=⟨p.1.val,(shape F).1.symm ▸ p.1.isLt⟩
  have rows:(numbered F).map List.length=F.map List.length:=by simp [numbered,rename,List.map_map,Function.comp_def]
  have len:(numbered F)[i].length=F[p.1].length:=by simp [i,numbered,rename]
  let j:Fin (numbered F)[i].length:=⟨p.2.val,len.symm ▸ p.2.isLt⟩
  have law:=in_write (numbered F) i j
  rw [rows] at law
  simpa only [file,numbered,rename,Fin.getElem_fin,List.getElem_map,i,j] using law

#print axioms original
end Paper7.PermissionFileAddress
