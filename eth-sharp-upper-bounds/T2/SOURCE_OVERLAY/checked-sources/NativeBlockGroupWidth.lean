import NativeBlockGroup

/-! Exact group bit layout on non-rejected executions. On rejection no
partial output mask is used. All blocks share actual original port order. -/
namespace SharpETH.Compact.NativeBlockGroup
open Paper7
open scoped BigOperators

variable {right : Bool}

def Group.totalWidth (g : Group right) := ∑ i : Fin g.n, g.width i

theorem true_width (g : Group right) (i : Fin g.n) (h : good g i=true) :
    (tail g i).length = g.width i := by
  unfold good code NativeBlockDecode.Job.answer at h
  unfold tail code NativeBlockDecode.Job.answer
  split <;> simp_all [List.length_take]
  exact g.fit i

def Group.widthAt (g : Group right) (i : Nat) : Nat :=
  if h : i<g.n then g.width ⟨i,h⟩ else 0

theorem accumulated_width (g : Group right) (ok : ∀ i : Fin g.n, good g i=true) (j : Nat) :
    (contents g j).2.length = ∑ i ∈ Finset.range j,g.widthAt i := by
  induction j with
  | zero => simp [contents]
  | succ j ih =>
    rw [contents,Finset.sum_range_succ,Group.widthAt]
    by_cases h : j<g.n
    · rw [dif_pos h,dif_pos h,List.length_append,ih,true_width g ⟨j,h⟩ (ok _)]
    · rw [dif_neg h,dif_neg h,ih,Nat.add_zero]

theorem width_sum (g : Group right) :
    (∑ i ∈ Finset.range g.n,g.widthAt i) = g.totalWidth := by
  unfold Group.totalWidth
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  exact dif_pos i.isLt

theorem accepted (g : Group right) (valid : g.result.headD false=true) :
    g.result.tail.length=g.totalWidth := by
  have p : g.result≠[false] := by
    intro h
    rw [h] at valid
    contradiction
  have all_ (i : Fin g.n) : good g i=true := by
    by_contra! h
    have eq : good g i=false := Bool.eq_false_of_not_eq_true h
    exact p ((invalid_iff g).mpr ⟨i,eq⟩)
  have tags : false∉(contents g g.n).1 := by
    intro y
    obtain ⟨i,_,h⟩ := (tags_mem g g.n _).mp y
    rw [all_ i] at h
    contradiction
  unfold Group.result
  rw [if_neg tags]
  change (contents g g.n).2.length=g.totalWidth
  rw [accumulated_width g all_,width_sum]

#print axioms true_width
#print axioms accepted
end SharpETH.Compact.NativeBlockGroup
