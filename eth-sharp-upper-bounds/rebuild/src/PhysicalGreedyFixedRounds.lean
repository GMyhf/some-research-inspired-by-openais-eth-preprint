import PhysicalGreedyRound
import PhysicalGreedyBudget

namespace ETHSharpOuter.PhysicalGreedy.Rounds
open Paper7 Paper7.NativeDfsControl ETHSharpOuter.PhysicalGreedy
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask size)

theorem fixed_rounds (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e K h : ℕ,
    ∀ n (xs : ℕ → Frame) (bank : ℕ → Bank) (T W : ℕ → ℕ),
    0<n →
    (∀ j≤3*n,(xs j).fuel=tally (3*n-j)) →
    (∀ j<3*n, xs (j+1) = { xs j with fuel := tally (3*n-(j+1)), accepted := pair (bank j).incumbentRank (xs j).accepted }) →
    (∀ j<3*n,FileCall.Returns D d (Fields.word (xs j).seed.encode) (Fields.word (bank j).encode) (T j) (W j)) →
    let states := fun j => (xs j).encode
    let p := fun j => C*((false::states j).length+(bank j).encode.length+1)^e
    let fixed := K*((states 0).length+(states (3*n)).length+1)^h
    ∃ u ≤ fixed + spent states (fun j=>p j+T j) (3*n),
      FileCall.Returns Z o (Fields.word (states 0)) (Fields.word (states (3*n))) u
        (max fixed (spaceAt states (fun j=>p j+W j) (3*n))) := by
  obtain ⟨A,a,C,e,step_⟩ := one D d
  obtain ⟨Z,o,K,h,run_⟩ := original A a
  refine ⟨Z,o,C,e,K,h,?_⟩
  intro n xs bank T W hn fuel next ready
  let states := fun j => (xs j).encode
  let p := fun j => C*((false::states j).length+(bank j).encode.length+1)^e
  let bound := fun j => p j+T j
  let room := fun j => p j+W j
  let flag := fun j => decide (3*n≤j)
  have local_ (j : ℕ) (hj : j<3*n) : ∃ u≤bound j,
      FileCall.Returns A a (Fields.word (false::states j)) (Fields.word (flag (j+1)::states (j+1))) u (room j) := by
    have f : (xs j).fuel = true::tally (3*n-(j+1)) := by
      rw [fuel j (by omega),show 3*n-j=(3*n-(j+1))+1 by omega,tally,List.replicate_succ]
      rfl
    let r : Round := ⟨xs j,tally (3*n-(j+1)),f,bank j⟩
    have out := step_ r (T j) (W j) (ready j hj)
    have fin_ : r.flag=flag (j+1) := by
      simp only [Round.flag,r,tally,List.length_replicate,flag,Nat.sub_eq_zero_iff_le]
    have state : r.next=xs (j+1) := (next j hj).symm
    simpa only [Round.input,r,fin_,state,states,p,bound,room] using out
  classical
  let t (j : ℕ) := if h : j<3*n then (local_ j h).choose else 0
  have running : Runs A a (3*n) states t room flag := by
    refine ⟨by simp [flag,show ¬3*n≤0 by omega],by simp [flag],?_⟩
    intro j hj
    refine ⟨by simp [flag,Nat.not_le.mpr hj],?_⟩
    simpa only [t,dif_pos hj] using (local_ j hj).choose_spec.2
  obtain ⟨u,hu,fini⟩ := run_ (3*n) states t room flag running
  refine ⟨u,hu.trans (Nat.add_le_add_left (spent_mono _ ?_) _),fini⟩
  intro j hj
  simpa only [t,dif_pos hj] using (local_ j hj).choose_spec.1

/-- Compact winning rank is always a legal candidate address; the bit-word
identity associates the physically emitted address with the proved minimum. -/
theorem winning_wire (rw cw limit top : ℕ) (body : Word) (score : ℕ → ℕ) (h : 0<limit)
    (h0 : score 0<top) :
    ∃ j < limit, (render rw cw limit body score top limit).incumbentRank=mask rw j ∧
      (render rw cw limit body score top limit).incumbentCount=mask cw (score j) ∧
      ∀ i<limit,score j≤score i := by
  let j := (bestAfter score top limit).1
  have j_ok : j<limit := (best_rank_fit score top limit).trans_le (by omega)
  have price := best_satisfies score top limit h h0
  refine ⟨j,j_ok,rfl,?_,?_⟩
  · exact congrArg (mask cw) price
  · intro i hi
    exact price.symm ▸ best_value_le score top limit i hi

#print axioms fixed_rounds
#print axioms winning_wire
end ETHSharpOuter.PhysicalGreedy.Rounds


