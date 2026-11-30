import Paper7.WordMemoryPublicSortEnumeration

/-! Increasing right endpoints and increasing dyadic block sizes give
the original sort traversal, including each explicit right reversal. -/
namespace Paper7.WordSimulation.Bitonic.PublicTrace

def stage (d b : ℕ):=Event.reverse (b+slots d) (slots d)::mergeGrid (d+1) b
def sortRow (k base i : ℕ):=(List.range k).flatMap (fun d=>if slots (d+1)∣i+1 then stage d (base+(i+1-slots (d+1))) else [])
def sortGrid (k base : ℕ):=tab (slots k) (sortRow k base)

theorem sort_succ (k base i : ℕ) : sortRow (k+1) base i=sortRow k base i++
    (if slots (k+1)∣i+1 then stage k (base+(i+1-slots (k+1))) else []):=by
  simp [sortRow,List.range_succ]

theorem sort_shift (k base i : ℕ):sortRow k base (slots k+i)=sortRow k (base+slots k) i:=by
  unfold sortRow;apply List.flatMap_congr;intro d hd
  have dvd:=slots_dvd (Nat.succ_le_of_lt (List.mem_range.mp hd))
  have test:slots (d+1)∣slots k+i+1↔slots (d+1)∣i+1:=by rw [Nat.add_assoc];exact (Nat.dvd_add_iff_right dvd).symm
  simp only [test]
  split
  · rename_i hit
    have le:=Nat.le_of_dvd (by omega : 0<i+1) hit
    congr 1;omega
  · rfl

theorem sort_generated (k base : ℕ):sortGrid k base=trace (sort k) base:=by
  induction k generalizing base with
  | zero=>rfl
  | succ k ih=>
    let h:=slots k
    have per (i : ℕ) (hi:i<slots (k+1)):
        sortRow (k+1) base i=sortRow k base i++if i+1=slots (k+1) then stage k base else []:=by
      rw [sort_succ]
      by_cases eq:i+1=slots (k+1)
      · simp [eq]
      · have no:¬slots (k+1)∣i+1:=fun d=>by have:=Nat.le_of_dvd (by omega : 0<i+1) d;omega
        rw [if_neg no,if_neg eq]
    have split:tab (slots (k+1)) (sortRow k base)=sortGrid k base++sortGrid k (base+h):=by
      rw [slots,tab_add,sortGrid,sortGrid];congr 1
      apply tab_eq;intro i _;exact sort_shift k base i
    rw [sortGrid,tab_eq _ _ _ per,last_at _ _ _ (slots_pos _),split,ih,ih]
    simp only [stage,merge_generated,sort,trace,List.append_assoc,List.cons_append,List.nil_append,h]

end Paper7.WordSimulation.Bitonic.PublicTrace
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.sort_generated
