import Paper7.AlgebraPermissionFileAddress
import Paper7.CircuitLanguageResidueSlices
import Paper7.NativeBinaryPrefixMemory

/-! The finite original signed clause file is read in its own compact
pointer format. Its arity terminator, actual sign and every pointer bit
are at the stated physical positions, including preceding empty rows. -/
namespace Paper7.PermissionExposedInputFile
open DefinitionalCNF PermissionIndexedFile CircuitEncoding.Code NativeBinary
  CircuitLanguages.Preparation WordSimulation.MultiTape
variable {n:ℕ}

def header (n m B:ℕ):=List.replicate B true++[false]++field B n++field B m
def row (B:ℕ) (C:Clause (Fin n)):=PermissionFileAddress.row B C
def ptr (B:ℕ) (p:Literal (Fin n)):=p.2::field B p.1.val
def start (F:CNF (Fin n)) (i:ℕ):ℕ:=let B:=PermissionIndexedFile.width n F.length;3*B+1+(clauses B (F.take i)).length
def pos (F:CNF (Fin n)) (c:Fin F.length) (j:ℕ):ℕ:=start F c.val+F[c].length+1+j*(PermissionIndexedFile.width n F.length+1)

theorem rows_eq (B:ℕ) (F:CNF (Fin n)):clauses B F=F.flatMap (row B):=by
  induction F with | nil=>rfl | cons C F ih=>simp [clauses,row,PermissionFileAddress.row,ih,List.append_assoc]
theorem lits_eq (B:ℕ) (C:Clause (Fin n)):literals B C=C.flatMap (ptr B):=by
  induction C with | nil=>rfl | cons x C ih=>simp [literals,ptr,ih]
theorem header_len (n m B:ℕ):(header n m B).length=3*B+1:=by
  simp [header,field_length];omega
theorem start_zero (F:CNF (Fin n)):start F 0=3*PermissionIndexedFile.width n F.length+1:=by simp [start,clauses]
theorem start_next (F:CNF (Fin n)) (c:Fin F.length):start F (c.val+1)=start F c.val+1+F[c].length*(PermissionIndexedFile.width n F.length+2):=by
  let B:=PermissionIndexedFile.width n F.length
  have split:clauses B (F.take (c.val+1))=clauses B (F.take c.val)++row B F[c]:=by
    rw [List.take_succ_eq_append_getElem c.isLt,rows_eq,rows_eq,List.flatMap_append,List.flatMap_singleton];rfl
  unfold start
  change 3*B+1+(clauses B (F.take (c.val+1))).length=3*B+1+(clauses B (F.take c.val)).length+1+F[c].length*(B+2)
  rw [split,List.length_append,show (row B F[c]).length=1+F[c].length*(B+2) from PermissionFileAddress.row_size ..];omega

theorem split (F:CNF (Fin n)) (c:Fin F.length):
    ∃pre suf:List Bool,write F=pre++row (PermissionIndexedFile.width n F.length) F[c]++suf ∧ pre.length=start F c.val:=by
  let B:=PermissionIndexedFile.width n F.length;let head:=header n F.length B
  refine ⟨head++clauses B (F.take c.val),clauses B (F.drop (c.val+1)),?_,?_⟩
  · have h:F=F.take c.val++F[c]::F.drop (c.val+1):=by simp only [Fin.getElem_fin,←List.drop_eq_getElem_cons c.isLt,List.take_append_drop]
    rw [show write F=head++clauses B F by simp [PermissionIndexedFile.write,head,header,B,List.append_assoc]]
    rw [rows_eq,show F.flatMap (row B)=(F.take c.val++F[c]::F.drop (c.val+1)).flatMap (row B) from congrArg _ h]
    simp only [rows_eq,List.flatMap_append,List.flatMap_cons,List.append_assoc];rfl
  · rw [List.length_append,header_len];rfl

theorem room (F:CNF (Fin n)) (c:Fin F.length):start F c.val+1+F[c].length*(PermissionIndexedFile.width n F.length+2)≤(write F).length:=by
  obtain ⟨pre,suf,h,hh⟩:=split F c
  rw [h,←hh,List.length_append,List.length_append,show (row (PermissionIndexedFile.width n F.length) F[c]).length=_ from PermissionFileAddress.row_size ..]
  omega

theorem at_slice (pre xs suf:List Bool):
    view (memory (pre++xs++suf)) pre.length xs.length=xs:=by
  let m:=memory (pre++xs++suf)
  have all_:view m 0 (pre++(xs++suf)).length=pre++(xs++suf):=by rw [←List.append_assoc];exact memory_view _
  obtain ⟨_,tail⟩:=view_split m 0 pre (xs++suf) all_
  rw [Nat.zero_add] at tail;exact (view_split m _ xs suf tail).1

theorem arity (F:CNF (Fin n)) (c:Fin F.length) (t:ℕ) (ht:t≤F[c].length):
    memory (write F) (start F c.val+t:ℕ)=decide (t<F[c].length):=by
  obtain ⟨pre,suf,split_,offset⟩:=split F c
  let C:=F[c];let B:=PermissionIndexedFile.width n F.length
  have lengths:C.length+1=(List.replicate C.length true++[false]).length:=by simp
  have form:List.replicate C.length true++[false]=List.ofFn (fun j:Fin (C.length+1)=>decide (j.val<C.length)):=by
    apply List.ext_getElem
    · simp
    · intro i hi h
      rw [List.getElem_ofFn]
      change (List.replicate C.length true++[false])[i]=decide (i<C.length)
      by_cases lt:i<C.length
      · rw [List.getElem_append_left (by simpa using lt),List.getElem_replicate,decide_eq_true lt]
      · have eq:i=C.length:=by simp only [List.length_ofFn] at h;omega
        subst i
        rw [List.getElem_append_right (by simp)]
        simp
  have v:=at_slice pre (List.replicate C.length true++[false]) (literals B C++suf)
  rw [←lengths,form] at v
  have full:write F=pre++(List.replicate C.length true++[false])++(literals B C++suf):=by
    rw [split_];simp only [row,PermissionFileAddress.row,List.append_assoc,C,B]
  have hv:view (memory (write F)) pre.length (C.length+1)=List.ofFn (fun j:Fin (C.length+1)=>decide (j.val<C.length)):=by
    rw [full,form];exact v
  rw [←offset];exact view_field _ pre.length (C.length+1) (fun j=>decide (j.val<C.length)) hv ⟨t,Nat.lt_succ_of_le ht⟩

#print axioms arity
#print axioms room
end Paper7.PermissionExposedInputFile
