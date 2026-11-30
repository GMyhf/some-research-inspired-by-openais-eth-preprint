import Paper7.NormalBarrierSparseWalshCITapeSignedLayout

/-! The grouped file has precisely one row for each occurring key and
contains the integer sum of every input contribution for that key.
Signed cancellation and zero-valued buckets are included. -/
namespace Paper7.NormalBarrier.SparseWalshCI.SignedGroup
open NativeDfsControl.Files

def value (k:Word) (r:Entry):ℤ:=if r.1=k then r.2 else 0
def mass (k:Word) (rs:List Entry):ℤ:=(rs.map (value k)).sum
theorem mass_append (k:Word) (xs ys:List Entry):mass k (xs++ys)=mass k xs+mass k ys:=by simp [mass]
theorem mass_cons (k:Word) (r:Entry) (xs:List Entry):mass k (r::xs)=value k r+mass k xs:=by simp [mass]
theorem combine (k:Word) (c:Option Entry) (r:Entry):mass k (flush c r)+value k (update c r)=mass k c.toList+value k r := by
  cases c with
  | none=>simp [flush,update,mass]
  | some q=>
    by_cases same:q.1=r.1
    · by_cases chosen:r.1=k <;>simp [flush,update,mass,value,same,chosen]
    · simp [flush,update,mass,same]
theorem total (k:Word) (c:Option Entry) (rs:List Entry):mass k (sums c rs)=mass k c.toList+mass k rs := by
  induction rs generalizing c with
  | nil=>simp [sums,mass]
  | cons r rs ih=>
    rw [sums,mass_append,ih,mass_cons]
    have eq_:=combine k c r
    simp only [Option.toList_some,mass_cons,show mass k []=0 from rfl,add_zero]
    linarith

theorem same_keys (k:Word) (c:Option Entry) (rs:List Entry):k∈(sums c rs).map Prod.fst↔k∈(c.toList++rs).map Prod.fst := by
  induction rs generalizing c with
  | nil=>simp [sums]
  | cons r rs ih=>
    simp only [sums,List.map_append,List.mem_append,ih,Option.toList_some,List.singleton_append,List.map_cons,List.mem_cons,update_key]
    cases c with
    | none=>simp [flush]
    | some q=>
      by_cases same:q.1=r.1 <;>simp [flush,same]

def rank (n:ℕ) (k:Word):=TapeRadix.rank n (k,[])
theorem rank_ticket (w n:ℕ) (r:Entry):TapeRadix.rank n (ticket w r)=rank n r.1 := by
  induction n with | zero=>rfl | succ n ih=>change TapeRadix.rank n (ticket w r)+_=rank n r.1+_;rw [ih];rfl
theorem increasing (w k:ℕ) (xs:List Entry):(arranged xs k).Pairwise (fun a b=>rank k a.1≤rank k b.1) := by
  have order:=TapeRadix.ordered (xs.map (ticket w)) k
  rw [sorted_tickets,List.pairwise_map] at order
  simpa only [rank_ticket] using order

theorem unique (k:ℕ) (c:Option Entry) (rs:List Entry)
    (ordered:(c.toList++rs).Pairwise (fun a b=>rank k a.1≤rank k b.1))
    (fixed:∀a∈c.toList++rs,a.1.length=k):((sums c rs).map Prod.fst).Nodup := by
  induction rs generalizing c with
  | nil=>cases c <;>simp [sums]
  | cons r rs ih=>
    let u:=update c r
    have tail: (r::rs).Pairwise (fun a b=>rank k a.1≤rank k b.1):=(List.pairwise_append.mp ordered).2.1
    have rest (a:Entry) (h:a∈r::rs):a.1.length=k:=fixed a (List.mem_append_right _ h)
    have s:u.1=r.1:=update_key c r
    have so:((some u).toList++rs).Pairwise (fun a b=>rank k a.1≤rank k b.1):=by
      change (u::rs).Pairwise _;rw [List.pairwise_cons];rw [List.pairwise_cons] at tail;exact ⟨fun a h=>s ▸ tail.1 a h,tail.2⟩
    have uf:∀a∈(some u).toList++rs,a.1.length=k:=by
      intro a h;change a∈u::rs at h;rcases List.mem_cons.mp h with eq_|later
      · rw [eq_,s];exact rest r (by simp)
      · exact rest a (List.mem_cons_of_mem _ later)
    have good:=ih (some u) so uf
    change ((flush c r++sums (some u) rs).map Prod.fst).Nodup
    cases c with
    | none=>simpa [flush] using good
    | some b=>
      by_cases hit:b.1=r.1
      · simpa [flush,hit] using good
      · simp only [flush,Option.toList_some,List.filter_cons,List.filter_nil,ne_eq,hit,not_false_eq_true,decide_true,if_true,
          List.singleton_append,List.map_cons,List.nodup_cons]
        refine ⟨?_,good⟩
        intro h
        have mem: b.1∈((some u).toList++rs).map Prod.fst:=(same_keys b.1 (some u) rs).mp h
        change b.1∈u.1::rs.map Prod.fst at mem
        rcases List.mem_cons.mp mem with first|remain
        · exact hit (first.trans s)
        · obtain ⟨q,hq,eq_⟩:=List.mem_map.mp remain
          have br:= (List.pairwise_append.mp ordered).2.2 b (by simp) r (by simp)
          have rq:rank k r.1≤rank k q.1:=(List.pairwise_cons.mp tail).1 _ hq
          rw [eq_] at rq
          have eqrank:=Nat.le_antisymm br rq
          exact hit ((TapeRadix.rank_identifies (b.1,[]) (r.1,[]) (fixed b (by simp)) (rest r (by simp))).mp eqrank)

theorem exact_buckets (k:ℕ) (xs:List Entry) (uniform:∀r∈xs,r.1.length=k):
    let ys:=sums none (arranged xs k)
    (ys.map Prod.fst).Nodup ∧ (∀key,key∈ys.map Prod.fst↔key∈xs.map Prod.fst) ∧
      ∀key,mass key ys=mass key xs := by
  have p:=perm xs k
  refine ⟨unique k none (arranged xs k) (increasing 0 k xs) (fun r h=>uniform r (p.mem_iff.mp h)),?_,?_⟩
  · intro key;exact (same_keys key none _).trans (p.map Prod.fst).mem_iff
  · intro key;rw [total];change 0+_=_;rw [zero_add];exact (p.map (value key)).sum_eq

end Paper7.NormalBarrier.SparseWalshCI.SignedGroup
#print axioms Paper7.NormalBarrier.SparseWalshCI.SignedGroup.exact_buckets

