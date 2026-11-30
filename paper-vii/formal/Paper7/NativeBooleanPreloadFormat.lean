import Paper7.NativeBooleanPublicPrefix

namespace Paper7.NativeBoolean.Specialize

theorem code_append (n before : ℕ) (as bs : List (Literal n)) :
    code n before (as++bs)=code n before as++code n (before+as.length) bs:=by
  induction as generalizing before with
  | nil=>simp only [List.nil_append,code,List.length_nil,Nat.add_zero]
  | cons a as ih=>
    simp only [List.cons_append,code,ih,List.length_cons]
    rw [show before+1+as.length=before+(as.length+1) from by omega]

theorem code_replicate (n before r : ℕ) (a : Literal n) :
    code n before (List.replicate r a)=(List.range r).map (fun j=>emit n (before+j) a):=by
  induction r with
  | zero=>rfl
  | succ r ih=>
    rw [List.replicate_succ' (a:=a),code_append,ih,List.length_replicate,List.range_succ,List.map_append]
    rfl

theorem code_constants (n before r : ℕ) (b : Bool) :
    code n before (List.replicate r (.inl b))=List.replicate r (.constant b):=by
  rw [code_replicate]
  simp only [emit,List.map_const',List.length_range]

theorem code_bank (n before raw total : ℕ) (f : Option ℕ→Literal n) :
    code n before ((bankSources raw total).map f)=
      code n before (List.replicate 18 (f none))++
      (List.range total).flatMap (fun i=>code n (before+18*(i+1)) (List.replicate 18 (f (some (raw+i))))) := by
  induction total with
  | zero=>simp only [bankSources,List.map_replicate,List.range_zero,List.flatMap_nil,List.append_nil]
  | succ total ih=>
    rw [bankSources,List.map_append,List.map_replicate,code_append,ih,List.length_map,bank_sources_length,
      List.range_succ,List.flatMap_append,List.flatMap_singleton,List.append_assoc]

theorem flatMap_range_values (xs : List A) (f : ℕ→List B) (g : A→List B)
    (point : ∀i (hi:i<xs.length),f i=g (xs.get ⟨i,hi⟩)) : (List.range xs.length).flatMap f=xs.flatMap g:=by
  induction xs generalizing f with
  | nil=>rfl
  | cons a xs ih=>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,List.flatMap_cons]
    have head:=point 0 (by simp)
    change f 0=g a at head
    rw [head]
    congr 1
    apply ih
    intro i hi
    exact point (i+1) (by simp only [List.length_cons];omega)

def copyBlock (p n : ℕ):=(List.range n).flatMap (fun i=>(List.range 18).map (fun j=>
  let before:=18*(p+i+1)+j
  Op.add (before+18*(n-1-i)) (before+18*n)))

def publicBlock (pre : List Bool):=List.replicate 18 (Op.constant false)++pre.flatMap (fun b=>List.replicate 18 (.constant b))

theorem prelude_spelling (pre : List Bool) (n : ℕ) : prelude pre n=publicBlock pre++copyBlock pre.length n:=by
  rw [prelude,sources,code_bank]
  simp only [source,Nat.zero_add,code_constants]
  rw [List.range_add,List.flatMap_append,List.flatMap_map]
  have pub : (List.range pre.length).flatMap
      (fun i=>code n (18*(i+1)) (List.replicate 18 (inputSource pre n i)))=
      pre.flatMap (fun b=>List.replicate 18 (Op.constant b)):=by
    apply flatMap_range_values
    intro i hi
    rw [inputSource,dif_pos hi,code_constants]
  rw [pub]
  unfold publicBlock copyBlock
  rw [List.append_assoc]
  congr 1
  congr 1
  apply List.flatMap_congr
  intro i hi
  have lim:=List.mem_range.mp hi
  have outside : ¬pre.length+i<pre.length:=by omega
  simp only [inputSource,dif_neg outside,Nat.add_sub_cancel_left,dif_pos lim,code_replicate,emit]

#print axioms prelude_spelling
end Paper7.NativeBoolean.Specialize
