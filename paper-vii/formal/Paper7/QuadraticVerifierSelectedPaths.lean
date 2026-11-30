import Paper7.QuadraticVerifierSelectedPolicy

/-! The backward pass chooses exactly those original nonlinear gates
which have a strict nonlinear successor in the same shared DAG. -/

namespace Paper7.QuadraticVerifier.SelectedPolicy
open SharedCircuit TruthCNF
variable {I : Type} {n : ℕ}

def nonlinearAt : {n : ℕ}→Program (Gate I) n→Fin n→Bool
  | _,.empty=>Fin.elim0
  | _,.push p g=>Fin.cons (nonlinearGate g) (nonlinearAt p)

/-- `path p i j` means that gate `j` is a strict predecessor of gate `i`.
The head case takes one real predecessor edge and continues inside the
previous table; the tail case embeds an old path without new edges. -/
def path : {n : ℕ}→Program (Gate I) n→Fin n→Fin n→Prop
  | _,.empty,_,_=>False
  | _,.push p g,i,j=>Fin.cases
      (Fin.cases False (fun j=>∃ k,feeds g k=true ∧ (k=j ∨ path p k j)) j)
      (fun i=>Fin.cases False (fun j=>path p i j) j) i

theorem path_head (p : Program (Gate I) n) (g : Gate I n) (i : Fin (n+1)) :
    ¬path (.push p g) i 0 := by
  refine Fin.cases ?_ (fun _=>?_) i <;> simp [path]

def wanted (p : Program (Gate I) n) (demand : Fin n→Bool) (j : Fin n) : Prop :=
  demand j=true ∨ ∃ k,(demand k=true ∨ nonlinearAt p k=true) ∧ path p k j

theorem wanted_head (p : Program (Gate I) n) (g : Gate I n) (demand : Fin (n+1)→Bool) :
    wanted (.push p g) demand 0 ↔ demand 0=true := by
  constructor
  · rintro (h|⟨k,_,hp⟩)
    · exact h
    · exact False.elim (path_head p g k hp)
  · exact Or.inl

theorem propagated (g : Gate I n) (demand : Fin (n+1)→Bool) (j : Fin n) :
    propagate g demand j=true ↔ demand j.succ=true ∨
      (demand 0=true ∨ nonlinearGate g=true) ∧ feeds g j=true := by
  simp only [propagate,Bool.or_eq_true,Bool.and_eq_true]

theorem wanted_tail (p : Program (Gate I) n) (g : Gate I n) (demand : Fin (n+1)→Bool)
    (j : Fin n) : wanted p (propagate g demand) j ↔ wanted (.push p g) demand j.succ := by
  constructor
  · rintro (present|⟨k,need,reach⟩)
    · rcases (propagated g demand j).mp present with present|⟨need,edge⟩
      · exact Or.inl present
      · exact Or.inr ⟨0,need,⟨j,edge,Or.inl rfl⟩⟩
    · rcases need with need|nl
      · rcases (propagated g demand k).mp need with present|⟨head,edge⟩
        · exact Or.inr ⟨k.succ,Or.inl present,reach⟩
        · exact Or.inr ⟨0,head,⟨k,edge,Or.inr reach⟩⟩
      · exact Or.inr ⟨k.succ,Or.inr nl,reach⟩
  · rintro (present|⟨k,need,reach⟩)
    · exact Or.inl ((propagated g demand j).mpr (Or.inl present))
    · revert need reach
      refine Fin.cases ?_ (fun k need reach=>?_) k
      · intro need reach
        obtain ⟨r,edge,h⟩:=reach
        rcases h with rfl|reach
        · exact Or.inl ((propagated g demand j).mpr (Or.inr ⟨need,edge⟩))
        · exact Or.inr ⟨r,Or.inl ((propagated g demand r).mpr (Or.inr ⟨need,edge⟩)),reach⟩
      · rcases need with present|nl
        · exact Or.inr ⟨k,Or.inl ((propagated g demand k).mpr (Or.inl present)),reach⟩
        · exact Or.inr ⟨k,Or.inr nl,reach⟩

theorem choose_iff (p : Program (Gate I) n) (demand : Fin n→Bool) (j : Fin n) :
    choose p demand j=true ↔ nonlinearAt p j=true ∧ wanted p demand j := by
  induction p with
  | empty=>exact Fin.elim0 j
  | @push n p g ih=>
    refine Fin.cases ?_ (fun j=>?_) j
    · simp only [choose,nonlinearAt,Fin.cons_zero,Bool.and_eq_true,wanted_head]
    · simpa only [choose,nonlinearAt,Fin.cons_succ,wanted_tail] using ih (propagate g demand) j

theorem cut_iff (p : Program (Gate I) n) (j : Fin n) :
    cut p j=true ↔ nonlinearAt p j=true ∧ ∃ k,nonlinearAt p k=true ∧ path p k j := by
  simpa only [cut,wanted,Bool.false_eq_true,false_or] using choose_iff p (fun _=>false) j

theorem terminal_uncut (p : Program (Gate I) n) (j : Fin n)
    (last : ∀ k,nonlinearAt p k=true→¬path p k j) : cut p j=false := by
  apply Bool.eq_false_iff.mpr
  intro cut
  obtain ⟨_,k,nl,reach⟩:=(cut_iff p j).mp cut
  exact last k nl reach

#print axioms cut_iff
#print axioms terminal_uncut
end Paper7.QuadraticVerifier.SelectedPolicy
