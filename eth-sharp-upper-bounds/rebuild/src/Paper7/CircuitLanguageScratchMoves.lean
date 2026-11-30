import Paper7.CircuitLanguageScratchProgram

/-! Relate one dispatched handler to its exact external and paired
work-tape edits. This also allows stopping an actual deterministic
scan at its first exhausted interval. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape ReductionLanguages

theorem moved (D : Decider) (out : Fin D.k) (ex : Store (Fin 2)) (b : Store (Fin D.k)) (m : Marks D.k)
    (pc dest : Pc) (r s : Fin D.q→Bool) (x : Changes (Fin 2)) (w : Changes (Fin D.k)) (marks : Fin D.k→Option Glyph)
    (f : command D out pc r (scanned (joined ex b m))=some (event dest s (scanned (joined ex b m)) x w marks)) :
    travel D out (framed ex b m pc r) (framed (change ex x) (change b w) (update b.head m marks) dest s) 1 := by
  have S:=FiniteControl.one (layout D.k) (command D out) (s:=framed ex b m pc r) f
  simpa only [framed,updated] using S

theorem first_stop (D : Decider) (out : Fin D.k) (S : ℕ→State (TapeId D.k) P D.q) (done : ℕ→Prop) (bound : ℕ)
    (final : done bound) (next : ∀j,¬done j→travel D out (S j) (S (j+1)) 1) :
    ∃t≤bound,done t ∧ travel D out (S 0) (S t) t := by
  classical
  have walk (n : ℕ) : (∃t<n,done t ∧ travel D out (S 0) (S t) t) ∨ travel D out (S 0) (S n) n := by
    induction n with
    | zero=>exact Or.inr rfl
    | succ n ih=>
      rcases ih with ⟨t,lt,done_,ran⟩|ran
      · exact Or.inl ⟨t,by omega,done_,ran⟩
      · by_cases stop_ : done n
        · exact Or.inl ⟨n,by omega,stop_,ran⟩
        · exact Or.inr (join ran (next n stop_))
  rcases walk bound with ⟨t,lt,done_,ran⟩|ran
  · exact ⟨t,lt.le,done_,ran⟩
  · exact ⟨bound,le_rfl,final,ran⟩

def positioned (b : Store I) (h : I→ℤ) : Store I := ⟨h,b.tape⟩
theorem move_only (b : Store I) (d : I→Fin 3) :
    change b ⟨d,fun _=>none⟩=positioned b (fun i=>b.head i+displacement (d i)) := by
  simp [change,positioned,kept]

end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.first_stop
