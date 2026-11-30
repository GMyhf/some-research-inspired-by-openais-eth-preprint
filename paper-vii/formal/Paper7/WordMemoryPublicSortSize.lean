import Paper7.WordMemoryPublicSortFile

/-! Exact comparison and reversal counts and a bit bound for the
compact ordinary file of public sorting operations. -/
namespace Paper7.WordSimulation.Bitonic.PublicTrace
open BitStream
def reversals : List Event→ℕ
  | []=>0 | .exchange _ _::r=>reversals r | .reverse _ _::r=>1+reversals r

theorem reversed_append (xs ys : List Event):reversals (xs++ys)=reversals xs+reversals ys:=by
  induction xs with | nil=>simp [reversals] | cons x xs ih=>cases x <;>simp [reversals,ih,Nat.add_assoc]
theorem reversals_cross (b h : ℕ):reversals (cross b h)=0:=by
  have zero (xs : List ℕ):reversals (xs.map (fun i=>Event.exchange (b+i) (b+h+i)))=0:=by
    induction xs with | nil=>rfl | cons i r ih=>exact ih
  exact zero _
theorem merge_reversals (k base : ℕ):reversals (trace (merge k) base)=0:=by
  induction k generalizing base with
  | zero=>rfl
  | succ k ih=>simp only [merge,trace,reversed_append,reversals_cross,ih,Nat.zero_add]
theorem sort_reversals (k base : ℕ):reversals (trace (sort k) base)+1=slots k:=by
  induction k generalizing base with
  | zero=>rfl
  | succ k ih=>
    simp only [sort,trace,reversed_append,merge_reversals,reversals,Nat.add_zero,slots]
    have left_:=ih base;have right_:=ih (base+slots k);omega
theorem accounting (xs : List Event):xs.length=comparisons xs+reversals xs:=by
  induction xs with | nil=>rfl | cons x xs ih=>cases x <;>simp [comparisons,reversals,ih] <;>omega
theorem events (k base : ℕ):(trace (sort k) base).length=(sort k).comparators+slots k-1:=by
  rw [accounting,counts];have:=sort_reversals k base;omega

theorem spans {k : ℕ} (n : Net k) (base : ℕ) : ∀e∈trace n base,(File.fields e).2.1≤base+slots k ∧ (File.fields e).2.2≤base+slots k:=by
  induction n generalizing base with
  | id=>simp [trace]
  | reverseRight k=>intro e h;obtain rfl:=List.mem_singleton.mp h;change base+slots k≤base+(slots k+slots k) ∧ slots k≤base+(slots k+slots k);omega
  | cross k=>
    intro e h;obtain ⟨j,m,rfl⟩:=List.mem_map.mp h;have:=List.mem_range.mp m
    change base+j≤base+(slots k+slots k) ∧ base+slots k+j≤base+(slots k+slots k);omega
  | seq a b ih jh=>intro e h;rcases List.mem_append.mp h with l|r;exact ih _ _ l;exact jh _ _ r
  | @half k a b ih jh=>
    intro e he;rcases List.mem_append.mp he with l|r
    · obtain ⟨x,y⟩:=ih base _ l;change _≤base+(slots k+slots k) ∧ _≤base+(slots k+slots k);omega
    · obtain ⟨x,y⟩:=jh (base+slots k) _ r;change _≤base+(slots k+slots k) ∧ _≤base+(slots k+slots k);omega

theorem File.entry_length (e : Event) (k : ℕ) (bound:(File.fields e).2.1≤slots k ∧ (File.fields e).2.2≤slots k):
    (File.entry e).length≤4*(k+1)+3:=by
  have width (a : ℕ) (fit:a≤slots k):addressWidth (a+1)≤k+1:=by
    apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    rw [pow_succ];rw [slots_pow] at fit;have:=Nat.two_pow_pos k;omega
  have l:=width _ bound.1;have r:=width _ bound.2
  simp only [File.entry,List.length_cons,List.length_append,Codec.bit_length,header];omega

theorem File.file_bound (k : ℕ):let es:=trace (sort k) 0
    (File.encode es).length≤(2*addressWidth (es.length+1)+1)+(4*(k+1)+3)*es.length:=by
  let es:=trace (sort k) 0
  have bound (e : Event) (he:e∈es):(File.entry e).length≤4*(k+1)+3:=
    File.entry_length _ _ (by simpa only [Nat.zero_add] using spans (sort k) 0 e he)
  have sum (xs : List Event) (fit:∀a∈xs,(File.entry a).length≤4*(k+1)+3):
      (xs.flatMap File.entry).length≤(4*(k+1)+3)*xs.length:=by
    induction xs with
    | nil=>simp
    | cons x r ih=>
      have h:=fit x List.mem_cons_self;have t:=ih (fun a hr=>fit a (List.mem_cons_of_mem _ hr))
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      exact (Nat.add_le_add h t).trans (le_of_eq (by ring))
  change (File.encode es).length≤_
  rw [File.encode,List.length_append,Codec.bit_length]
  exact Nat.add_le_add_left (sum es bound) _

end Paper7.WordSimulation.Bitonic.PublicTrace
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.File.file_bound
