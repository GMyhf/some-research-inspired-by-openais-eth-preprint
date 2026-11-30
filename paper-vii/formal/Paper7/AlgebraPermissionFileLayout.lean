import Paper7.AlgebraPermissionFilePins

/-! The serialized file as literal fixed bits and one marked sign bit
per actual owner. The complete header, pointers, row framing and cloned
links participate in this description. -/
namespace Paper7.PermissionFileLayout
open DefinitionalCNF PermissionIndexedFile CircuitEncoding.Code
open scoped Classical
noncomputable section
variable {n:ℕ}{I:Type}
abbrev Tag (I:Type):=Bool⊕I
abbrev Row (n:ℕ)(I:Type):=List (Fin n×Tag I)
def val (f:I→Bool):Tag I→Bool:=Sum.elim id f
def fixed (s:List Bool):List (Tag I):=s.map Sum.inl
def readRow (f:I→Bool)(r:Row n I):Clause (Fin n):=r.map (fun p=>(p.1,val f p.2))
def signs (B:ℕ):Row n I→List (Tag I)
  | []=>[]
  | p::r=>p.2::fixed (field B p.1.val)++signs B r
def records (B:ℕ):List (Row n I)→List (Tag I)
  | []=>[]
  | r::rs=>fixed (List.replicate r.length true++[false])++signs B r++records B rs
def program (rs:List (Row n I)):List (Tag I):=
  let B:=PermissionIndexedFile.width n rs.length
  fixed (List.replicate B true++[false]++field B n++field B rs.length)++records B rs

theorem fixed_values (f:I→Bool)(s:List Bool):(fixed s).map (val f)=s:=by simp [fixed,val,Function.comp_def]
theorem sign_values (f:I→Bool)(B:ℕ)(r:Row n I):(signs B r).map (val f)=literals B (readRow f r):=by
  induction r with | nil=>rfl | cons p r ih=> simp [signs,readRow,literals,fixed_values,ih]
theorem record_values (f:I→Bool)(B:ℕ)(rs:List (Row n I)):
    (records B rs).map (val f)=clauses B (rs.map (readRow f)):=by
  induction rs with | nil=>rfl | cons r rs ih=>simp [records,clauses,readRow,fixed_values,sign_values,ih,List.append_assoc]
theorem values (f:I→Bool)(rs:List (Row n I)):
    (program rs).map (val f)=PermissionIndexedFile.write (rs.map (readRow f)):=by
  simp [program,PermissionIndexedFile.write,fixed_values,record_values,List.append_assoc]

def isOwner (i:I)(s:Tag I):Bool:=decide (s=Sum.inr i)
theorem fixed_count (i:I)(s:List Bool):(fixed s).countP (isOwner i)=0:=by
  apply List.countP_eq_zero.mpr;intro t mem;obtain ⟨b,_,rfl⟩:=List.mem_map.mp mem;simp [isOwner]
theorem sign_count (i:I)(B:ℕ)(r:Row n I):
    (signs B r).countP (isOwner i)=r.countP (fun t=>isOwner i t.2):=by
  induction r with | nil=>rfl | cons p r ih=>simp only [signs,List.countP_cons,List.countP_append,fixed_count,zero_add,ih];omega
theorem record_count (i:I)(B:ℕ)(rs:List (Row n I)):
    (records B rs).countP (isOwner i)=(rs.map (fun r=>r.countP (fun t=>isOwner i t.2))).sum:=by
  induction rs with | nil=>rfl | cons p r ih=>simp [records,fixed_count,sign_count,ih]
theorem count (i:I)(rs:List (Row n I)):
    (program rs).countP (isOwner i)=(rs.map (fun r=>r.countP (fun t=>isOwner i t.2))).sum:=by
  unfold program;rw [List.countP_append,fixed_count,zero_add,record_count]

#print axioms values
#print axioms count
end
end Paper7.PermissionFileLayout
