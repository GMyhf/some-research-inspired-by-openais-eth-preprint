import Paper7.AlgebraPermissionExposedInputFile

/-! The real binary source pointer at every original clause and literal
ordinal denotes exactly its declared variable. -/
namespace Paper7.PermissionExposedInputFile
open DefinitionalCNF PermissionIndexedFile CircuitEncoding.Code NativeBinary CircuitLanguages.Preparation
variable {n:ℕ}

theorem split_literal (F:CNF (Fin n)) (c:Fin F.length) (j:Fin F[c].length):
    ∃a s:List Bool,write F=a++ptr (PermissionIndexedFile.width n F.length) F[c][j]++s ∧ a.length=pos F c j.val:=by
  let C:=F[c];let B:=PermissionIndexedFile.width n F.length
  obtain ⟨pre,suf,h,hl⟩:=split F c
  let a:=pre++List.replicate C.length true++[false]++literals B (C.take j.val)
  let s:=literals B (C.drop (j.val+1))++suf
  refine ⟨a,s,?_,?_⟩
  · have frag:C=C.take j.val++C[j]::C.drop (j.val+1):=by
      change C=C.take j.val++C[j.val]'j.isLt::C.drop (j.val+1)
      rw [←List.drop_eq_getElem_cons (l:=C) j.isLt,List.take_append_drop]
    have lit:literals B C=literals B (C.take j.val)++ptr B C[j]++literals B (C.drop (j.val+1)):=by
      rw [lits_eq,show C.flatMap (ptr B)=(C.take j.val++C[j]::C.drop (j.val+1)).flatMap (ptr B) from congrArg _ frag]
      simp only [lits_eq,List.flatMap_append,List.flatMap_cons,List.append_assoc]
    rw [h];change pre++(List.replicate C.length true++[false]++literals B C)++suf=a++ptr B C[j]++s
    rw [lit];simp only [a,s,List.append_assoc]
  · simp only [a,List.length_append,List.length_replicate,List.length_cons,List.length_nil,literal_length,List.length_take,
      Nat.min_eq_left (show j.val≤C.length from j.isLt.le),hl,pos,C,B]

theorem sign_bit (F:CNF (Fin n)) (c:Fin F.length) (j:Fin F[c].length):
    memory (write F) (pos F c j.val)=F[c][j].2:=by
  obtain ⟨a,s,h,hl⟩:=split_literal F c j
  let B:=PermissionIndexedFile.width n F.length;let z:=F[c][j]
  have hv:=at_slice a [z.2] (field B z.1.val++s)
  have form:write F=a++[z.2]++(field B z.1.val++s):=by
    calc write F=a++ptr B z++s:=h
         _=_:=by simp only [ptr,List.append_assoc,List.cons_append,List.nil_append]
  rw [←form] at hv
  have out:=view_field (memory (write F)) a.length 1 (fun _:Fin 1=>z.2) hv 0
  simpa only [Fin.val_zero,Nat.add_zero,hl] using out

theorem original_pointer (F:CNF (Fin n)) (c:Fin F.length) (j:Fin F[c].length):
    ResidueSlices.number (memory (write F)) (pos F c j.val+1) (PermissionIndexedFile.width n F.length)=F[c][j].1.val:=by
  obtain ⟨a,s,h,hl⟩:=split_literal F c j
  let z:=F[c][j];let B:=PermissionIndexedFile.width n F.length
  have form:write F=(a++[z.2])++field B z.1.val++s:=by
    calc write F=a++ptr B z++s:=h
         _=_:=by simp only [ptr,List.append_assoc,List.cons_append,List.nil_append]
  have hv:=at_slice (a++[z.2]) (field B z.1.val) s
  rw [←form,field_length,List.length_append] at hv
  have pz:ResidueSlices.rawBits (memory (write F)) (pos F c j.val+1) B=FiniteThreshold.digits B z.1.val:=by
    funext t;rw [←hl]
    exact view_field _ _ _ _ hv t
  have top:n+F.length+1≤2^B:=Nat.le_pow_clog (by decide) _
  have bound:z.1.val<2^B:=by have:=z.1.isLt;omega
  exact (congrArg FiniteThreshold.number pz).trans (FiniteThreshold.number_digits B z.1.val bound)

#print axioms original_pointer
#print axioms sign_bit
end Paper7.PermissionExposedInputFile
