import Paper7.CircuitSparsePrimes

/-! Stopping the physical increasing-candidate loop as soon as its
prime quota reaches zero yields exactly the source's filtered-and-
truncated list. The controller never receives the stopping time. -/
namespace Paper7.CircuitLanguages.Preparation.PrimeStop
def found (i : ℕ) := (List.range i).filter Sparse.trial
theorem zero : found 0=[]:=rfl
theorem two : found 2=[]:=by decide
theorem next (i : ℕ) : found (i+1)=found i++(if Sparse.trial i then [i] else []) := by
  rw [found,List.range_succ,List.filter_append]
  cases e:Sparse.trial i <;>simp [found,e]
theorem grows (i : ℕ) : (found i).length≤(found (i+1)).length ∧ (found (i+1)).length≤(found i).length+1 := by
  rw [next];cases Sparse.trial i <;>simp

theorem extends_ {i j : ℕ} (le : i≤j) : ∃tail,found j=found i++tail := by
  induction j,le using Nat.le_induction with
  | base=>exact ⟨[],(List.append_nil _).symm⟩
  | succ j _ ih=>obtain ⟨tail,e⟩:=ih;rw [next,e,List.append_assoc];exact ⟨_,rfl⟩
theorem monotone : Monotone (fun i=>(found i).length) := by
  intro i j le;change (found i).length≤(found j).length;obtain ⟨tail,eq⟩:=extends_ le;rw [eq,List.length_append];omega
theorem enough (Q : ℕ) : ∃i,Q≤(found i).length := by
  have eq: (Sparse.sift Q).length≥Q := by
    have h:=(Sparse.exact_list Q).1
    rw [Sparse.first,List.length_take] at h
    omega
  exact ⟨Sparse.limit Q+1,eq⟩

def stop (Q : ℕ) := Nat.find (enough Q)
theorem cap (Q : ℕ) : stop Q≤Sparse.limit Q+1 := by
  apply Nat.find_min'
  have h:=(Sparse.exact_list Q).1
  rw [Sparse.first,List.length_take] at h
  change Q≤(Sparse.sift Q).length;omega
theorem complete (Q : ℕ) : (found (stop Q)).length=Q := by
  have ge:=Nat.find_spec (enough Q)
  change Q≤(found (stop Q)).length at ge
  by_cases z:stop Q=0
  · rw [z,zero,List.length_nil] at ge ⊢;omega
  · let i:=stop Q-1
    have back : i+1=stop Q:=by dsimp only [i];omega
    have lt : i<stop Q:=by omega
    have strict:=Nat.find_min (enough Q) lt
    have step_ : (found (stop Q)).length≤(found i).length+1:=back ▸ (grows i).2
    omega

theorem before (Q i : ℕ) (h : i<stop Q) : (found i).length<Q := Nat.lt_of_not_ge (Nat.find_min (enough Q) h)
theorem base (Q : ℕ) (pos : 0<Q) : 2≤stop Q := by
  by_contra! lt
  have le:=monotone lt.le
  change (found (stop Q)).length≤(found 2).length at le
  rw [two,complete,List.length_nil] at le;omega

theorem exact_list (Q : ℕ) : found (stop Q)=Sparse.first Q := by
  obtain ⟨tail,eq⟩:=extends_ (cap Q)
  change found (stop Q)=(found (Sparse.limit Q+1)).take Q
  rw [eq]
  exact (show (found (stop Q)++tail).take Q=found (stop Q) from by
    calc
      _ = (found (stop Q)++tail).take (found (stop Q)).length := congrArg (fun j=>(found (stop Q)++tail).take j) (complete Q).symm
      _ = _ := List.take_left).symm
end Paper7.CircuitLanguages.Preparation.PrimeStop
#print axioms Paper7.CircuitLanguages.Preparation.PrimeStop.exact_list
