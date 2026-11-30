import Paper7.GraphExactThreeShape

/-! Original literal usage can only decrease in the complete transformation.
Each private bit occurs in its seven forcing clauses and at most once in
the padded row. All variable, clause and literal bounds are simultaneous. -/
namespace Paper7.GraphExactThree
open DefinitionalCNF CNFCloning
open scoped BigOperators Classical
variable {V : Type} [DecidableEq V] (F : CNF V)

def hits {A : Type} [DecidableEq A] (v : A) (c : Clause A) := c.countP (fun a => decide (a.1=v))

theorem count_sum {A : Type} [DecidableEq A] (h : CNF A) (v : A) :
    occurrences h v=∑i : Fin h.length,hits v h[i] := by
  rw [occurrences,List.countP_flatten,←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map h (hits v)).symm

theorem block_sum (v : Name F) :
    occurrences (expanded F) v=∑i : Fin F.length,occurrences (block F i) v := by
  change occurrences ((List.finRange F.length).flatMap (block F)) v=_
  have each (l : List (Fin F.length)) : occurrences (l.flatMap (block F)) v=(l.map (fun i => occurrences (block F i) v)).sum := by
    induction l with
    | nil => simp [occurrences]
    | cons i l ih => simp only [List.flatMap_cons,occurrences_append,ih,List.map_cons,List.sum_cons]
  rw [each,←List.ofFn_eq_map,List.sum_ofFn]

theorem empty_count {A : Type} [DecidableEq A] {s : CNF A} (v : A)
    (miss : ∀c∈s,∀l∈c,l.1≠v) : occurrences s v=0 := by
  rw [occurrences,List.countP_eq_zero]
  intro l hl
  obtain ⟨c,hc,h⟩:=List.mem_flatten.mp hl
  exact by simp [miss c hc l h]

theorem old_count (i : Fin F.length) (v : V) :
    occurrences (block F i) (Sum.inl v)=hits v F[i] := by
  have pre : hits (Sum.inl v) (prefix_ F i)=hits v F[i] := by
    simp [hits,prefix_,List.countP_map,Function.comp_def]
  by_cases h : F[i].length<3
  · let s : Short F := ⟨i,h⟩
    rw [block,dif_pos h,occurrences_append]
    have off : occurrences (rename (owner F s) force) (Sum.inl v)=0 := by
      apply empty_count
      intro c hc l hl
      obtain ⟨C,_,rfl⟩:=List.mem_map.mp hc
      obtain ⟨a,_,rfl⟩:=List.mem_map.mp hl
      exact Sum.inr_ne_inl
    rw [off,Nat.zero_add]
    change ((prefix_ F i++filler F s)++[]).countP _=_
    rw [List.append_nil,List.countP_append]
    have nt : (filler F s).countP (fun l => decide (l.1=Sum.inl v))=0 := by
      apply List.countP_eq_zero.mpr
      intro t ht
      obtain ⟨k,_,rfl⟩:=List.mem_map.mp ht
      simp [owner]
    exact (congrArg₂ (·+·) pre nt).trans (Nat.add_zero _)
  · rw [block,dif_neg h]
    simpa only [occurrences,List.flatten_cons,List.flatten_nil,List.append_nil] using pre

theorem short_only (s : Short F) (j : Fin 3) (i : Fin F.length) (neq : i≠s.val) :
    occurrences (block F i) (owner F s j)=0 := by
  apply empty_count
  intro c hc l hl
  have pre {c' : Clause (Name F)} (a : c'=prefix_ F i) (b : l∈c') : l.1≠owner F s j := by
    rw [a] at b
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp b
    exact Sum.inl_ne_inr
  by_cases h : F[i].length<3
  · rw [block,dif_pos h] at hc
    have different (k : Fin 3) : owner F ⟨i,h⟩ k≠owner F s j := fun e =>
      neq (congrArg (fun z : Short F×Fin 3 => z.1.val) (Sum.inr.inj e))
    rcases List.mem_append.mp hc with hard|one
    · obtain ⟨C,_,rfl⟩:=List.mem_map.mp hard
      obtain ⟨a,_,rfl⟩:=List.mem_map.mp hl
      exact different _
    · rw [List.mem_singleton.mp one] at hl
      rcases List.mem_append.mp hl with lft|rt
      · exact pre rfl lft
      · obtain ⟨k,_,rfl⟩:=List.mem_map.mp rt
        exact different _
  · rw [block,dif_neg h] at hc
    exact pre (List.mem_singleton.mp hc) hl

theorem dose {A : Type} [DecidableEq A] (f : CNF A) (nd : ∀c∈f,(c.map Prod.fst).Nodup) (v : A) :
    occurrences f v≤f.length := by
  rw [count_sum]
  calc
    _ ≤ ∑ _ : Fin f.length,1 := by
      apply Finset.sum_le_sum
      intro i _
      have h := List.nodup_iff_count_le_one.mp (nd f[i] (List.getElem_mem i.isLt)) v
      simpa only [List.count_eq_countP,List.countP_map,beq_iff_eq,decide_eq_true_eq,hits,Function.comp_def] using h
    _ = _ := by simp

theorem old_occurs (v : V) : occurrences (expanded F) (.inl v)=occurrences F v := by
  rw [block_sum,count_sum]
  exact Finset.sum_congr rfl (fun i _ => old_count F i v)

theorem private_occurs (hyp : ∀c∈F,c.length≤3 ∧ (c.map Prod.fst).Nodup) (s : Short F) (j : Fin 3) :
    occurrences (expanded F) (owner F s j)≤8 := by
  rw [block_sum,Finset.sum_eq_single s.1]
  · have shape := block_shape F s.val (hyp _ (List.getElem_mem ..)).1 (hyp _ (List.getElem_mem ..)).2
    exact (dose _ (fun c hc => (shape.2 c hc).2) _).trans shape.1
  · intro i _ neq
    exact short_only F s j i neq
  · simp

end Paper7.GraphExactThree
#print axioms Paper7.GraphExactThree.old_occurs
#print axioms Paper7.GraphExactThree.private_occurs
