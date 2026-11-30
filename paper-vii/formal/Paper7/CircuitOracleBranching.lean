import Paper7.CircuitOracleStages

/-! A binary nondeterministic finite oracle transition table. Stop
a branch as soon as it halts. Its accepting multiplicity is one,
including an early halt, and a timed-out branch contributes zero. -/

namespace Paper7.CircuitLanguages.Relativized
open WordSimulation.MultiTape Hidden

structure Branching (q k : ℕ) where
  main : Machine q k
  fork : Fin (2^(q+k*2))→Option (Action q k 2×Action q k 2)

instance : Encodable (Branching q k) := Encodable.ofLeftInverse
  (fun M => (M.main,M.fork)) (fun p => ⟨p.1,p.2⟩) (fun _ => rfl)

namespace Branching
variable (M : Branching q k)

def choice (C : Config q k 2) := M.fork (code (read C))

def terminal (C : Config q k 2) := match M.choice C with
  | some _ => 0
  | none => (M.main.readout C).toNat

def count (answer : Word→Bool) (elapsed : ℕ) (C : Config q k 2) : ℕ→ℕ
  | 0 => M.terminal C
  | t+1 => match M.choice C with
    | some (a,b) => count answer (elapsed+1) (applyAction a C) t+count answer (elapsed+1) (applyAction b C) t
    | none => match M.main.command C with
      | .halt => (C.register M.main.accept).toNat
      | .localOp a => count answer (elapsed+1) (applyAction a C) t
      | .ask a b => count answer (elapsed+1) (applyAction (if answer (M.main.scan C 0 elapsed) then b else a) C) t

def tree (elapsed : ℕ) (C : Config q k 2) : ℕ→Tree Word ℕ
  | 0 => .done (M.terminal C)
  | t+1 => match M.choice C with
    | some (a,b) => (tree (elapsed+1) (applyAction a C) t).bind (fun x =>
      (tree (elapsed+1) (applyAction b C) t).bind (fun y => .done (x+y)))
    | none => match M.main.command C with
      | .halt => .done (C.register M.main.accept).toNat
      | .localOp a => tree (elapsed+1) (applyAction a C) t
      | .ask a b => .call (M.main.scan C 0 elapsed) (fun z => tree (elapsed+1) (applyAction (if z then b else a) C) t)

theorem tree_count (answer : Word→Bool) (elapsed : ℕ) (C : Config q k 2) (t : ℕ) :
    Tree.value answer (M.tree elapsed C t)=M.count answer elapsed C t := by
  induction t generalizing elapsed C with
  | zero => rfl
  | succ t ih =>
    rw [tree,count]
    cases h : M.choice C with
    | none =>
      cases op : M.main.command C with
      | halt => rfl
      | localOp a => exact ih _ _
      | ask a b => exact ih _ _
    | some p =>
      obtain ⟨a,b⟩ := p
      simp only [(Tree.bind_exact ..).1,Tree.value,ih]

theorem count_bound (answer : Word→Bool) (elapsed : ℕ) (C : Config q k 2) (t : ℕ) :
    M.count answer elapsed C t≤2^t := by
  induction t generalizing elapsed C with
  | zero =>
    rw [count,terminal]
    split
    · simp
    · cases M.main.readout C <;> decide
  | succ t ih =>
    rw [count,pow_succ]
    split
    · next _ a b _ =>
        have l := ih (elapsed+1) (applyAction a C)
        have r := ih (elapsed+1) (applyAction b C)
        omega
    · split
      · have pos := Nat.two_pow_pos t
        cases C.register M.main.accept <;> simp; omega
      · next a _ => exact (ih _ _).trans (by omega)
      · exact (ih _ _).trans (by omega)

theorem tree_lengths (elapsed : ℕ) (C : Config q k 2) (t maxLen : ℕ) (fit : elapsed+t≤maxLen) :
    TreeSub.All (fun s : Word => s.length≤maxLen) (M.tree elapsed C t) := by
  induction t generalizing elapsed C with
  | zero => trivial
  | succ t ih =>
    rw [tree]
    split
    · apply TreeSub.bind_all _ _ _ (ih _ _ (by omega))
      intro x
      exact TreeSub.bind_all _ _ _ (ih _ _ (by omega)) (fun _ => trivial)
    · split
      · trivial
      · exact ih _ _ (by omega)
      · exact ⟨(M.main.scan_length C 0 elapsed).trans (by omega),fun _ => ih _ _ (by omega)⟩

end Branching
end Paper7.CircuitLanguages.Relativized
#print axioms Paper7.CircuitLanguages.Relativized.Branching.tree_count
#print axioms Paper7.CircuitLanguages.Relativized.Branching.tree_lengths
