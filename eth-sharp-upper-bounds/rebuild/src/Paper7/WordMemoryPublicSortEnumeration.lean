import Paper7.WordMemoryPublicSortMeaning

/-! Bounded loops over wire positions enumerate a complete binary
network. Merge blocks are met in preorder (decreasing dyadic size at
a left endpoint), sort blocks in postorder (increasing size at a right
endpoint). The resulting sequence will equal the old recursive trace. -/
namespace Paper7.WordSimulation.Bitonic.PublicTrace

def tab (n : ℕ) (f : ℕ→List α):=(List.range n).flatMap f
theorem tab_eq (n : ℕ) (f g : ℕ→List α) (h:∀i<n,f i=g i):tab n f=tab n g:=
  List.flatMap_congr fun i hi=>h i (List.mem_range.mp hi)
theorem tab_add (n h : ℕ) (f : ℕ→List α):tab (n+h) f=tab n f++tab h (fun i=>f (n+i)):=by
  simp only [tab,List.range_add,List.flatMap_append,List.flatMap_map]
theorem first_at (n : ℕ) (f : ℕ→List α) (xs : List α) (pos:0<n):
    tab n (fun i=>(if i=0 then xs else [])++f i)=xs++tab n f:=by
  cases n with
  | zero=>omega
  | succ n=>
    rw [tab,tab,List.range_succ_eq_map]
    simp only [if_true,List.flatMap_cons,List.flatMap_map,List.append_assoc,Nat.succ_ne_zero,if_false,List.nil_append]

theorem last_at (n : ℕ) (f : ℕ→List α) (xs : List α) (pos:0<n):
    tab n (fun i=>f i++if i+1=n then xs else [])=tab n f++xs:=by
  cases n with
  | zero=>omega
  | succ n=>
    have earlier:tab n (fun i=>f i++if i+1=n+1 then xs else [])=tab n f:=by
      apply tab_eq;intro i h;rw [if_neg (by omega),List.append_nil]
    simp only [tab,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,if_true,List.append_assoc]
    change tab n (fun i=>f i++if i+1=n+1 then xs else [])++_=tab n f++_
    rw [earlier]

theorem slots_dvd {i k : ℕ} (h:i≤k):slots i∣slots k:=by simpa only [slots_pow] using pow_dvd_pow 2 h

def mergeRow (k base i : ℕ):=(List.range k).reverse.flatMap (fun d=>if slots (d+1)∣i then cross (base+i) (slots d) else [])
def mergeGrid (k base : ℕ):=tab (slots k) (mergeRow k base)

theorem merge_succ (k base i : ℕ):mergeRow (k+1) base i=
    (if slots (k+1)∣i then cross (base+i) (slots k) else [])++mergeRow k base i:=by
  simp [mergeRow,List.range_succ]

theorem merge_shift (k base i : ℕ):mergeRow k base (slots k+i)=mergeRow k (base+slots k) i:=by
  unfold mergeRow;apply List.flatMap_congr;intro d hd
  have lo:d<k:=List.mem_range.mp (List.mem_reverse.mp hd)
  have dvd:=slots_dvd (Nat.succ_le_of_lt lo)
  have test:slots (d+1)∣slots k+i↔slots (d+1)∣i:=(Nat.dvd_add_iff_right dvd).symm
  simp only [test,Nat.add_assoc]

theorem merge_generated (k base : ℕ):mergeGrid k base=trace (merge k) base:=by
  induction k generalizing base with
  | zero=>rfl
  | succ k ih=>
    let h:=slots k
    have per (i : ℕ) (hi:i<slots (k+1)):
        mergeRow (k+1) base i=(if i=0 then cross base h else [])++mergeRow k base i:=by
      rw [merge_succ]
      by_cases eq:i=0
      · subst i;simp [h]
      · have no:¬slots (k+1)∣i:=fun d=>Nat.not_le_of_gt hi (Nat.le_of_dvd (by omega) d)
        rw [if_neg no,if_neg eq]
    have split:tab (slots (k+1)) (mergeRow k base)=mergeGrid k base++mergeGrid k (base+h):=by
      rw [slots,tab_add,mergeGrid,mergeGrid];congr 1
      apply tab_eq;intro i _;exact merge_shift k base i
    rw [mergeGrid,tab_eq _ _ _ per,first_at _ _ _ (slots_pos _),split,ih,ih]
    rfl

end Paper7.WordSimulation.Bitonic.PublicTrace
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.merge_generated
