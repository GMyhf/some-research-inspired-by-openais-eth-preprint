import Paper7.NormalBarrierSparseBall

/-! A total, bounded-round executable sparse learner. Even outside its
promise, the returned candidate has at most the prescribed number of
stored monomials. No degree or sparsity test is assumed correct there. -/

namespace Paper7.NormalBarrier.SparseRecognition
open scoped BigOperators
abbrev F := ZMod 2
abbrev Support (w : ℕ) := Finset (Fin w)
variable {w : ℕ}

def greedy (t : ℕ) (f : Support w→F) : List (Fin w)→Support w→Support w→Support w
  | [],Z,_=>Z
  | i::ids,Z,O=>if test t f (insert i Z) O then greedy t f ids (insert i Z) O
      else greedy t f ids Z (insert i O)

theorem greedy_eq (t : ℕ) (f : Support w→F) (ids : List (Fin w)) (Z O : Support w) :
    greedy t f ids Z O=NormalBarrier.greedy t f ids Z O := by
  induction ids generalizing Z O with
  | nil=>rfl
  | cons i ids ih=>simp only [greedy,NormalBarrier.greedy,test_eq,ih]

def select (t : ℕ) (f : Support w→F) := greedy t f (List.finRange w) ∅ ∅

theorem select_correct (T : Finset (Support w)) (c : Support w→F) (t : ℕ) (cap : T.card≤t)
    (nonzero : ∃X,moment T c X≠0) : Winner (moment T c) ∅ ∅ (select t (moment T c)) := by
  obtain ⟨X,hX⟩:=nonzero
  rw [select,greedy_eq]
  exact NormalBarrier.greedy_correct T c t cap _ _ _ (List.nodup_finRange w)
    (by simp) (by simp) (by simp) ⟨X,Finset.empty_subset _,by simp,hX⟩

def recover (t : ℕ) : ℕ→(Support w→F)→List (Support w×F)
  | 0,_=>[]
  | fuel+1,f=>if test t f ∅ ∅ then
      let E:=select t f
      (Eᶜ,f E)::recover t fuel (remove f Eᶜ (f E)) else []

theorem length_bound (t fuel : ℕ) (f : Support w→F) : (recover t fuel f).length≤fuel := by
  induction fuel generalizing f with
  | zero=>rfl
  | succ fuel ih=>
    simp only [recover]
    split_ifs
    · simpa only [List.length_cons] using Nat.succ_le_succ (ih _)
    · simp

def listValue : List (Support w×F)→Support w→F
  | [],_=>0
  | (A,v)::rows,D=>(if Disjoint A D then v else 0)+listValue rows D

theorem recover_value (t fuel : ℕ) (T : Finset (Support w)) (c : Support w→F)
    (nonzero : ∀A∈T,c A≠0) (cap : T.card≤t) (steps : T.card≤fuel) :
    ∀D,listValue (recover t fuel (moment T c)) D=moment T c D := by
  induction fuel generalizing T with
  | zero=>
    have empty:T=∅:=Finset.card_eq_zero.mp (by omega)
    simp [recover,listValue,empty,moment]
  | succ fuel ih=>
    rw [recover]
    split_ifs with yes
    · have check:NormalBarrier.test t (moment T c) ∅ ∅=true:=by rw [←test_eq];exact yes
      obtain ⟨X,_,_,hit⟩:=(test_correct T c t cap ∅ ∅ (by simp)).mp check
      let E:=select t (moment T c)
      have win:=select_correct T c t cap ⟨X,hit⟩
      obtain ⟨member,value⟩:=winning_coefficient T c E win
      have fewer:(T.erase Eᶜ).card≤fuel:=by
        rw [Finset.card_erase_of_mem member];omega
      have rest:=ih (T.erase Eᶜ) (fun A hA=>nonzero A (Finset.mem_erase.mp hA).2)
        ((Finset.card_le_card (Finset.erase_subset ..)).trans cap) fewer
      intro D
      change (if Disjoint Eᶜ D then moment T c E else 0)+
        listValue (recover t fuel (remove (moment T c) Eᶜ (moment T c E))) D=moment T c D
      rw [value,remove_eval T c member,rest]
      exact (add_comm ..).trans (Finset.sum_erase_add _ _ member)
    · have check:¬NormalBarrier.test t (moment T c) ∅ ∅=true:=by rw [←test_eq];exact yes
      have empty:T=∅:=by
        by_contra ne
        obtain ⟨D,_,hit⟩:=sparse_radius T c t (Finset.nonempty_iff_ne_empty.mpr ne) nonzero cap
        exact check ((test_correct T c t cap ∅ ∅ (by simp)).mpr
          ⟨D,Finset.empty_subset _,by simp,hit⟩)
      simp [listValue,empty,moment]

def coefficients : List (Support w×F)→Support w→F
  | [],_=>0
  | (A,v)::rows,U=>(if A=U then v else 0)+coefficients rows U

theorem coefficient_eval (rows : List (Support w×F)) (X : Support w) :
    anf (coefficients rows) X=listValue rows Xᶜ := by
  induction rows with
  | nil=>simp [coefficients,anf,listValue]
  | cons av rows ih=>
    rcases av with ⟨A,v⟩
    simp only [anf,coefficients,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_powerset]
    change (if A⊆X then v else 0)+anf (coefficients rows) X=_
    rw [ih]
    simp [listValue,disjoint_compl_right_iff]

private theorem coefficient_zero (rows : List (Support w×F)) (U : Support w)
    (missing : U∉(rows.map Prod.fst).toFinset) : coefficients rows U=0 := by
  induction rows with
  | nil=>rfl
  | cons av rows ih=>
    rcases av with ⟨A,v⟩
    simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,not_or] at missing
    simp only [coefficients,if_neg (Ne.symm missing.1),zero_add]
    exact ih missing.2

theorem support_in_list (rows : List (Support w×F)) :
    supportOf (coefficients rows)⊆(rows.map Prod.fst).toFinset := by
  intro U alive
  by_contra missing
  exact (Finset.mem_filter.mp alive).2 (coefficient_zero rows U missing)

theorem candidate_bound (rows : List (Support w×F)) :
    (supportOf (coefficients rows)).card≤rows.length :=
  (Finset.card_le_card (support_in_list rows)).trans
    ((List.toFinset_card_le _).trans_eq (List.length_map ..))

#print axioms length_bound
#print axioms recover_value
#print axioms coefficient_eval
#print axioms candidate_bound
end Paper7.NormalBarrier.SparseRecognition
