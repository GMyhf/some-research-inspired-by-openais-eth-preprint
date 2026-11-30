import Paper7.NormalBarrierSparseWalshCITapeKeyedSums

/-! A compressed sparse dictionary has the same lookup at every key,
including keys absent from the emitted file. Its output cardinality
is bounded by the number of real input tickets. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.KeyedSums
open NativeDfsControl.Files
def saved {I:Type} [DecidableEq I] (c:Code I) (xs:List (I×ℤ)):=
  (keys c xs).map (fun i=>(i,sum_ i xs))
theorem uniqueSum {I:Type} [DecidableEq I] (xs:List I) (un:xs.Nodup) (f:I→ℤ) (i:I):
    sum_ i (xs.map (fun j=>(j,f j)))=(if i∈xs then f i else 0) := by
  induction xs with
  | nil=>simp [sum_]
  | cons j xs ih=>
    have tail:=ih (List.nodup_cons.mp un).2
    by_cases same:j=i
    · subst j;have missing: i∉xs:=(List.nodup_cons.mp un).1
      rw [if_neg missing] at tail
      change (if i=i then f i else 0)+sum_ i (xs.map (fun j=>(j,f j)))=_
      simp [tail]
    · change (if j=i then f j else 0)+sum_ i (xs.map (fun j=>(j,f j)))=_
      simp [same,Ne.symm same,tail]
theorem absent {I:Type} [DecidableEq I] (i:I) (xs:List (I×ℤ)) (h:i∉xs.map Prod.fst):sum_ i xs=0 := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    have ne:a.1≠i:=fun eq_=>h (by simp [eq_])
    have tail:i∉xs.map Prod.fst:=fun mem=>h (List.mem_cons_of_mem _ mem)
    change (if a.1=i then a.2 else 0)+sum_ i xs=_;rw [if_neg ne,ih tail,add_zero]
theorem stored {I:Type} [DecidableEq I] (c:Code I) (xs:List (I×ℤ)) (i:I):sum_ i (saved c xs)=sum_ i xs := by
  rw [saved,uniqueSum _ (unique c xs)]
  by_cases m:i∈keys c xs
  · rw [if_pos m]
  · rw [if_neg m,absent i xs (fun h=>m ((occurs c xs i).2 h))]
theorem card {I:Type} (c:Code I) (xs:List (I×ℤ)):(keys c xs).length≤xs.length := by
  have h:=SignedGroup.total_count none (SignedGroup.arranged (entries c xs) c.width)
  simp only [Option.toList_none,List.length_nil,zero_add,(SignedGroup.perm _ _).length_eq,entries,List.length_map] at h
  have eq_:=congrArg List.length (encoded c xs);simp only [List.length_map] at eq_
  exact eq_.le.trans h
end Paper7.NormalBarrier.SparseWalshCI.KeyedSums
#print axioms Paper7.NormalBarrier.SparseWalshCI.KeyedSums.stored

