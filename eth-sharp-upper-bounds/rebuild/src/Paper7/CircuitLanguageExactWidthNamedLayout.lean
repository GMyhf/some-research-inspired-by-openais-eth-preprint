import Paper7.CircuitLanguageExactWidthNamedBlanks

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open NativeBoolean CircuitEncoding.Code Relativized
def opRow (D : Description) (B i : ℕ):List Bool:=((at_ D.write i).map (bytes_ B D.inputs)).getD []
def headings (D : Description) (B : ℕ):=Fields.unary B++(field B D.inputs++(field B (fileLength D+base D.inputs)))
def parts (D : Description) (B : ℕ):List (List Bool):=
  [headings D B]++(((List.range (fileLength D)).reverse.map (opRow D B))++
  (((List.range (base D.inputs)).reverse.map (primaryBytes B D.inputs))++
  (((List.range (fileLength D)).map (blankRow D B))++[field B D.inputs])))

theorem full_ops (D : Description) (B : ℕ):
    (List.range (fileLength D)).reverse.flatMap (opRow D B)=D.body.reverse.flatMap (bytes_ B D.inputs):=by
  let F:=fun j=>at_ D.write j
  have compress (xs : List ℕ):xs.flatMap (opRow D B)=(xs.filterMap F).flatMap (bytes_ B D.inputs):=by
    induction xs with
    | nil=>rfl
    | cons i xs ih=>rw [List.flatMap_cons,ih,List.filterMap_cons];unfold opRow;cases h:F i <;>simp [F] at h ⊢ <;> simp [h]
  have end_ (n : ℕ) (size:D.write.length≤n):(List.range n).filterMap F=D.body:=by
    induction n with
    | zero=>
      have l:D.write.length=0:=by omega
      simpa only [l] using output_rows D
    | succ n ih=>
      by_cases small:D.write.length≤n
      · have blank:F n=none:=by simp only [F,at_,List.getElem?_eq_none small,Option.bind_none]
        rw [List.range_succ,List.filterMap_append,List.filterMap_cons,blank,List.filterMap_nil,List.append_nil,ih small]
      · have e:D.write.length=n+1:=by omega
        rw [←e];exact output_rows D
  rw [compress,List.filterMap_reverse,end_ _ (symbols_small D)]

theorem mapped (xs : List α) (f : α→List β) (N : ℕ) (cap:xs.length≤N):
    (List.range N).flatMap (fun i=>(xs[i]?.map f).getD [])=xs.flatMap f:=by
  induction xs generalizing N with
  | nil=>simp
  | cons a as ih=>
    cases N with | zero=>simp at cap | succ N=>
      rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
      simp only [List.getElem?_cons_zero,Option.map_some,Option.getD_some,List.getElem?_cons_succ,List.flatMap_cons]
      rw [ih N (by simpa using cap)]

theorem full_blanks (D : Description) (B : ℕ):
    (List.range (fileLength D)).flatMap (blankRow D B)=(List.replicate (extra D) (literalBytes B false)).flatten:=by
  let mk:=fun s=>(paddingWords B s).flatten
  have eq (i : ℕ):blankRow D B i=((D.write[i]?).map mk).getD []:=by unfold blankRow;cases D.write[i]? <;>rfl
  rw [funext eq,mapped D.write mk (fileLength D) (symbols_small D),←physical_extra D B]
  change D.write.flatMap (fun s=>(paddingWords B s).flatten)=(D.write.flatMap (paddingWords B)).flatten
  induction D.write with
  | nil=>rfl
  | cons s xs ih=>simp only [List.flatMap_cons,List.flatten_append,ih]

theorem parts_flat (D : Description):
    (parts D (width D.inputs (fileLength D+base D.inputs))).flatten=expandedBytes D:=by
  simp only [parts,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,←List.flatMap_def]
  rw [full_ops,full_blanks]
  simp only [expandedBytes,headings,List.append_assoc]

theorem row_lengths (D : Description) (B : ℕ) (r : List Bool) (hi:r∈parts D B):
    r.length≤7*(6+2*B)+3*B+2:=by
  have literal_:(literalBytes B false).length=6+2*B:=put_length .. 
  have raw (o : NativeBoolean.Op):(bytes_ B D.inputs o).length=6+2*B:=by
    cases o <;>simp [bytes_,literalBytes,wireBytes,put,field_length] <;>omega
  have seed_ (i : ℕ):(primaryBytes B D.inputs i).length=6+2*B:=by
    unfold primaryBytes;cases source D.inputs i <;>simp [literalBytes,put,field_length] <;>omega
  simp only [parts,List.mem_append,List.mem_singleton,List.mem_map] at hi
  rcases hi with rfl|⟨i,_,rfl⟩|⟨j,_,rfl⟩|⟨i,_,rfl⟩|rfl
  · simp [headings,Fields.unary,field_length];omega
  · unfold opRow;cases at_ D.write i <;> simp [raw];omega
  · rw [seed_];omega
  · unfold blankRow
    cases D.write[i]? with
    | none=>simp
    | some s=>simp only [Option.map_some,Option.getD_some,paddingWords];cases terminal_ s <;>simp [literal_] <;>omega
  · rw [field_length];omega

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.parts_flat
