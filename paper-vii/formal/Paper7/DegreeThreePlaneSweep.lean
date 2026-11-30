import Paper7.DegreeThreePlaneSchedule

/-! The crossing list is realizable in a vertical strip by successive
adjacent exchanges. The moving new strand is initially last and passes
exactly the already-installed larger destination ranks, in the same
order as the actual graph construction. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Sweep
variable {I J:Type}
inductive Moves:List (Option J)→List J→List (Option J)→Prop
  | done (xs):Moves xs [] xs
  | swap (before after:List (Option J)) (i:J) (other:List J) (finish):
    Moves (before++none::some i::after) other finish→
    Moves (before++some i::none::after) (i::other) finish

theorem exchange (before:List (Option J)) (cross:List J) (after:List (Option J)):
    Moves (before++cross.reverse.map some++none::after) cross
      (before++none::(cross.reverse.map some++after)):=by
  induction cross generalizing after with
  | nil=>simpa only [List.reverse_nil,List.map_nil,List.append_nil,List.nil_append] using Moves.done (before++none::after)
  | cons j other ih=>
    have h:=Moves.swap (before++other.reverse.map some) after j other
      (before++none::(other.reverse.map some++some j::after)) (by simpa only [List.append_assoc] using ih (some j::after))
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append] using h

def sorted (rank:J→ℕ) (xs:List J):List J:=xs.mergeSort (fun i j=>decide (rank i≤rank j))
theorem increasing (rank:J→ℕ) (xs:List J):(sorted rank xs).Pairwise (fun i j=>rank i≤rank j):=by
  let cmp:=fun i j:J=>decide (rank i≤rank j)
  have t:∀a b c,cmp a b=true→cmp b c=true→cmp a c=true:=by
    intro a b c e f;exact decide_eq_true (le_trans (of_decide_eq_true e) (of_decide_eq_true f))
  have h:∀a b,(cmp a b || cmp b a)=true:=by
    intro a b;rcases le_total (rank a) (rank b) with h|h <;>simp [cmp,h]
  exact (List.sorted_mergeSort t h _).imp (fun e=>of_decide_eq_true e)

def lows (rank:J→ℕ) (cut:ℕ) (xs:List J):List J:=xs.filter (fun j=>decide (rank j≤cut))
def highs (rank:J→ℕ) (cut:ℕ) (xs:List J):List J:=xs.filter (fun j=>decide (cut<rank j))
theorem pieces (rank:J→ℕ) (cut:ℕ) (xs:List J) (order:xs.Pairwise (fun a b=>rank a≤rank b)):
    lows rank cut xs++highs rank cut xs=xs:=by
  induction xs with
  | nil=>rfl
  | cons j xs ih=>
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp order
    by_cases le_:rank j≤cut
    · simpa only [lows,highs,List.filter_cons,decide_eq_true le_,decide_eq_false (not_lt.mpr le_),if_true,if_false,List.cons_append]
        using congrArg (List.cons j) (ih tail)
    · have lt:=lt_of_not_ge le_
      have no:(lows rank cut xs)=[]:=List.filter_eq_nil_iff.mpr (fun x hx h=>le_ ((head x hx).trans (of_decide_eq_true h)))
      have full:(highs rank cut xs)=xs:=List.filter_eq_self.mpr (fun x hx=>decide_eq_true (lt.trans_le (head x hx)))
      simp only [lows,highs,List.filter_cons,decide_eq_false le_,decide_eq_true lt,if_true]
      change lows rank cut xs++j::highs rank cut xs=j::xs
      rw [no,full];rfl

def bank (rank:I→ℕ) (old:List I):List (Fin old.length):=sorted (fun j=>rank old[j]) (List.finRange old.length)
theorem inventory (rank:I→ℕ) (p:I) (old:List I) (injects:Function.Injective (fun j:Fin old.length=>rank old[j])):
    Schedule.crossings rank p old=(highs (fun j:Fin old.length=>rank old[j]) (rank p) (bank rank old)).reverse:=by
  let key:=fun j:Fin old.length=>rank old[j]
  let rel:=fun i j=>key j≤key i
  letI:IsAntisymm (Fin old.length) rel:=⟨fun a b h f=>injects (le_antisymm f h)⟩
  have perm:(bank rank old).Perm (List.finRange old.length):=List.mergeSort_perm _ _
  let after:=highs key (rank p) (bank rank old)
  have same:(Schedule.crossings rank p old).Perm after.reverse:=by
    apply (List.mergeSort_perm _ _).trans
    exact (perm.filter _).symm.trans (List.reverse_perm _).symm
  have order:after.reverse.Pairwise rel:=List.pairwise_reverse.mpr ((increasing key _).filter _)
  exact List.eq_of_perm_of_sorted same (Schedule.descending rank p old) order

theorem inserted (rank:I→ℕ) (p:I) (old:List I) (injects:Function.Injective (fun j:Fin old.length=>rank old[j]))
    (outside:List (Option (Fin old.length))):
    let key:=fun j:Fin old.length=>rank old[j]
    let before:=lows key (rank p) (bank rank old)
    let after:=highs key (rank p) (bank rank old)
    Moves ((bank rank old).map some++none::outside) (Schedule.crossings rank p old)
      (before.map some++none::(after.map some++outside)):=by
  dsimp only
  let key:=fun j:Fin old.length=>rank old[j]
  let lo:=lows key (rank p) (bank rank old);let hi:=highs key (rank p) (bank rank old)
  have split:lo++hi=bank rank old:=pieces key (rank p) _ (increasing key _)
  have h:=exchange (lo.map some) hi.reverse outside
  rw [List.reverse_reverse] at h
  rw [inventory rank p old injects]
  change Moves ((bank rank old).map some++none::outside) hi.reverse (lo.map some++none::(hi.map some++outside))
  rw [←split,List.map_append]
  exact h
end Paper7.DegreeThreeHamiltonian.PlaneCross.Sweep
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Sweep.inserted
