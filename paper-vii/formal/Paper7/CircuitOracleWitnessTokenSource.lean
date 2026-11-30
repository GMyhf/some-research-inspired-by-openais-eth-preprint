import Paper7.CircuitOracleWitnessTokens

namespace Paper7.CircuitLanguages.Relativized.WitnessTokens
open WitnessSearch WitnessShape Gates

theorem table_count (c : Circuit w) (xs : List (Fin w)):width_ (xs.flatMap (record_ c))=xs.length:=by
  induction xs with | nil=>rfl | cons i xs ih=>rw [List.flatMap_cons,width_append,record_width,ih,List.length_cons,Nat.one_add]
theorem table_value (c : Circuit w) (s : Word) (xs : List (Fin w)) (offset : ℕ)
    (order:∀j,∀h:j<xs.length,(xs[j]).val=offset+j):
    render (xs.flatMap (record_ c)) (s.drop offset)=xs.flatMap (fun i=>WitnessShape.record_ c i (controls s i)):=by
  induction xs generalizing offset with
  | nil=>rfl
  | cons i xs ih=>
    have at_:i.val=offset:=by simpa only [List.getElem_cons_zero,Nat.add_zero] using order 0 (by simp)
    have next_ (j : ℕ) (h:j<xs.length):(xs[j]).val=offset+1+j:=by
      have step:=order (j+1) (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using h)
      simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using step
    rw [List.flatMap_cons,List.flatMap_cons,rendered,record_value,record_width,List.head?_drop,List.drop_drop,ih (offset+1) next_]
    simp only [controls,at_]

theorem original (e : ℕ→ℕ) (c : Circuit w) (s : Word):
    render (script e c) s=WitnessSearch.address e c s:=by
  have tab:render (table c) s=switches c s:=by
    have eq:=table_value c s (List.finRange w) 0 (fun j h=>by simp only [List.getElem_finRange,Nat.zero_add];rfl)
    simpa only [List.drop_zero] using eq
  rw [actual,script,rendered,plain_render,plain_width,List.drop_zero,rendered,tab,plain_render]

theorem choices (e : ℕ→ℕ) (c : Circuit w):width_ (script e c)=w:=by
  simp only [script,width_append,plain_width,table,table_count,List.length_finRange,Nat.zero_add,Nat.add_zero]
theorem full_size (e : ℕ→ℕ) (c : Circuit w):footprint (script e c)=(WitnessSearch.address e c []).length:=
  (render_length (script e c) []).symm.trans (congrArg List.length (original e c []))

def rowFlags (c : Circuit w):Word:=List.replicate 5 false++(true::false::List.replicate (2*WitnessShape.wide c) false)
theorem record_flags (c : Circuit w) (i : Fin w):flags (record_ c i)=rowFlags c:=by
  rw [record_,flag_append,plain_flags]
  change List.replicate 5 false++(true::false::flags (plain (fields c i)))=_
  rw [plain_flags];simp only [fields,List.length_append,CircuitEncoding.Code.field_length,rowFlags,two_mul]
theorem block_size (c : Circuit w):(rowFlags c).length=span c:=by simp [rowFlags,span];omega
theorem each_flag (c : Circuit w) (i : ℕ):((rowFlags c)[i]?).getD false=true ↔ i=5:=by
  by_cases small:i<5
  · rw [rowFlags,List.getElem?_append_left (by simpa using small),List.getElem?_replicate_of_lt small]
    simp only [Option.getD_some,Bool.false_eq_true,false_iff];omega
  · rw [rowFlags,List.getElem?_append_right (by simp;omega),List.length_replicate]
    by_cases point:i=5
    · subst i;exact ⟨fun _=>rfl,fun _=>rfl⟩
    · obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : i-5≠0)
      rw [hj,List.getElem?_cons_succ]
      cases j <;>simp [List.getElem?_replicate,point];split <;>rfl

theorem repeated_flags (c : Circuit w) (xs : List (Fin w)):flags (xs.flatMap (record_ c))=(List.replicate xs.length (rowFlags c)).flatten:=by
  induction xs with | nil=>rfl | cons i xs ih=>rw [List.flatMap_cons,flag_append,record_flags,ih,List.length_cons,List.replicate_succ,List.flatten_cons]

theorem pattern (e : ℕ→ℕ) (c : Circuit w):flags (script e c)=List.replicate (preamble c).length false++
    ((List.replicate w (rowFlags c)).flatten++List.replicate (suffix_ e c).length false):=by
  simp only [script,flag_append,plain_flags,table,repeated_flags,List.length_finRange]

end Paper7.CircuitLanguages.Relativized.WitnessTokens
#print axioms Paper7.CircuitLanguages.Relativized.WitnessTokens.original
