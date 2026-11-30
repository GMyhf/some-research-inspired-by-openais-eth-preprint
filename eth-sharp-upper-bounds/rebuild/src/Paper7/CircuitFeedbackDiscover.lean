import Paper7.CircuitFeedbackFactors
import Paper7.NormalBarrierSparseStreamCost

namespace Paper7.CircuitBlocks.Feedback
open Boundary NormalBarrier.SparseRecognition CapacityPatternsFinite
open scoped BigOperators

def mask (S:Finset (Signal w g)):Cut w g:=fun i=>decide (i∈S)

def blocks (w g:ℕ):List (Option (Signal w g)):=none::(signals w g).map some

theorem block_listed (b:Option (Signal w g)):b∈blocks w g:=by
  cases b with
  | none=>exact List.mem_cons_self ..
  | some j=>exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,listed _,rfl⟩)

def accepts (p:Graph w g) (h:ℕ) (S:Finset (Signal w g)):Bool:=
  (blocks w g).all (fun b=>decide ((freeList p (mask S) b).length≤h))

theorem accepts_iff (p:Graph w g) (h:ℕ) (S:Finset (Signal w g)):accepts p h S=true↔
    ∀b,Fintype.card ((splitGraph p (mask S)).Priv b)≤h:=by
  simp only [accepts,List.all_eq_true,decide_eq_true_eq,free_size]
  exact ⟨fun a b=>a b (block_listed b),fun a b _=>a b⟩

/-- Use the first successful small-set leaf. Neither the remaining
branches nor their candidate lists are materialized by this traversal. -/
def first [DecidableEq V] (q:Finset V→Bool):List V→ℕ→Finset V→Option (Finset V)
  | [],_,S=>if q S then some S else none
  | _::_,0,S=>if q S then some S else none
  | i::ids,k+1,S=>match first q ids (k+1) S with
    | some D=>some D
    | none=>first q ids k (insert i S)

theorem first_hit [DecidableEq V] (q:Finset V→Bool) (ids:List V) (k:ℕ) (S:Finset V):
    (first q ids k S).isSome=(scan q ids k S).hit:=by
  induction ids generalizing k S with
  | nil=>cases e:q S <;>simp [first,scan,e]
  | cons i ids ih=>
    cases k with
    | zero=>cases e:q S <;>simp [first,scan,e]
    | succ k=>
      have left_:=ih (k+1) S
      cases e:first q ids (k+1) S with
      | none=>
        have no_:(scan q ids (k+1) S).hit=false:=by simpa only [e,Option.isSome_none] using left_.symm
        simpa only [first,e,scan,no_,Bool.false_eq_true,if_false] using ih k (insert i S)
      | some D=>
        have yes:(scan q ids (k+1) S).hit=true:=by simpa only [e,Option.isSome_some] using left_.symm
        simp [first,scan,e,yes]

theorem found [DecidableEq V] (q:Finset V→Bool) (ids:List V) (k:ℕ) (S D:Finset V)
    (got:first q ids k S=some D):q D=true ∧ ∃A∈small ids k,D=A∪S:=by
  induction ids generalizing k S with
  | nil=>
    simp only [first] at got;split at got
    · next yes=>cases got;exact ⟨yes,∅,by simp [small],by simp⟩
    · contradiction
  | cons i ids ih=>
    cases k with
    | zero=>
      simp only [first] at got;split at got
      · next yes=>cases got;exact ⟨yes,∅,by simp [small],by simp⟩
      · contradiction
    | succ k=>
      cases e:first q ids (k+1) S with
      | some T=>
        simp only [first,e,Option.some.injEq] at got;subst T
        obtain ⟨yes,A,mem_,eq⟩:=ih (k+1) S e
        exact ⟨yes,A,List.mem_append_left _ mem_,eq⟩
      | none=>
        simp only [first,e] at got
        obtain ⟨yes,A,mem_,eq⟩:=ih k (insert i S) got
        exact ⟨yes,insert i A,List.mem_append_right _ (List.mem_map.mpr ⟨A,mem_,rfl⟩),by simpa [Finset.insert_union,Finset.union_insert] using eq⟩

theorem candidates (w g k:ℕ):(small (signals w g) k).length=volume (w+g) k:=by
  have id_:(signals w g).toFinset=Finset.univ:=by ext a;simp [listed]
  have eq:(small (signals w g) k).toFinset=informationSet (Signal w g) k:=by
    ext A;simp only [List.mem_toFinset,small_mem _ _ (no_repeats w g),id_,Finset.subset_univ,true_and,mem_informationSet]
  rw [←List.toFinset_card_of_nodup (small_nodup _ _ (no_repeats w g)),eq,card_informationSet]
  simp [Signal]

def discover (p:Graph w g) (k h:ℕ):=first (accepts p h) (signals w g) k ∅

theorem discovery (p:Graph w g) (k h:ℕ):
    (discover p k h).isSome=true ↔ ∃S:Finset (Signal w g),S.card≤k ∧ ∀b,Fintype.card ((splitGraph p (mask S)).Priv b)≤h:=by
  simp only [discover,first_hit,scan_value,Finset.union_empty,small_mem _ _ (no_repeats w g),accepts_iff]
  constructor
  · rintro ⟨S,⟨_,size⟩,ok⟩;exact ⟨S,size,ok⟩
  · rintro ⟨S,size,ok⟩;exact ⟨S,⟨fun i _=>List.mem_toFinset.mpr (listed i),size⟩,ok⟩

theorem selected_ (p:Graph w g) (k h:ℕ) {S:Finset (Signal w g)} (yes:discover p k h=some S):
    S.card≤k ∧ ∀b,Fintype.card ((splitGraph p (mask S)).Priv b)≤h:=by
  obtain ⟨ok,A,mem_,eq⟩:=found _ _ _ ∅ S yes
  rw [Finset.union_empty] at eq;subst A
  exact ⟨((small_mem _ _ (no_repeats w g) S).mp mem_).2,(accepts_iff ..).mp ok⟩

theorem visits (p:Graph w g) (k h:ℕ):
    let t:=scan (accepts p h) (signals w g) k ∅
    t.queries≤volume (w+g) k ∧ t.calls≤(w+g+1)*volume (w+g) k ∧ t.peak≤w+g+1:=by
  have n:(signals w g).length=w+g:=by simp [signals]
  exact ⟨by simpa only [candidates] using scan_queries (accepts p h) (signals w g) k ∅,
    by simpa only [candidates,n] using scan_calls (accepts p h) (signals w g) k ∅,
    by simpa only [n] using scan_peak (accepts p h) (signals w g) k ∅⟩

end Paper7.CircuitBlocks.Feedback
#print axioms Paper7.CircuitBlocks.Feedback.discovery
#print axioms Paper7.CircuitBlocks.Feedback.selected_
#print axioms Paper7.CircuitBlocks.Feedback.visits

