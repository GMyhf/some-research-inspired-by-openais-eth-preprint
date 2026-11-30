import Paper7.CircuitOracleCounterPieces

/-! A finite ordinary fragment with no oracle instruction has an
explicit path of moves to its first stop. Later stationary steps can
be dropped without changing its terminal data. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.Streams
open WordSimulation.MultiTape

def Local (c : Code r p) : Prop := ∀i sn a b,c.fetch i sn≠.ask a b

theorem ordinary_op (op : CounterCode.Instr (Fin p) Bool r) (sn : Snap r) (a b : Fin p) : instruction sn op≠.ask a b := by
  cases op <;> simp [instruction]

theorem local_arith (c : CounterCode.Stmt Bool r) : Local (statement c) :=
  fun _ sn a b=>ordinary_op _ sn a b

theorem local_link {a : Code r p} {b : Code r q} (A : Local a) (B : Local b) : Local (link a b) := by
  intro i sn u v
  refine Fin.addCases (fun i=>?_) (fun j=>?_) i
  · rw [left_fetch]
    cases h : a.fetch i sn with
    | stop | move=>simp [route]
    | ask l t=>exact False.elim (A _ _ _ _ h)
  · rw [right_fetch]
    cases h : b.fetch j sn with
    | stop | move=>simp [route]
    | ask l t=>exact False.elim (B _ _ _ _ h)

inductive Path (c : Code r p) (x : ReductionLanguages.Input) : State r p→State r p→ℕ→Prop
  | empty (s) : Path c x s s 0
  | next {s z e t} : c.fetch s.pc (snapshot x s)=.move e→Path c x (edit s e) z t→Path c x s z (t+1)

theorem path_of_steps (c : Code r p) (pure : Local c) (x : ReductionLanguages.Input) (A : Word→Bool) (s : State r p) (n : ℕ) :
    ∃t≤n,Path c x s (steps c x A s n) t := by
  induction n generalizing s with
  | zero=>exact ⟨0,le_rfl,Path.empty _⟩
  | succ n ih=>
    cases op : c.fetch s.pc (snapshot x s) with
    | stop=>
      have h := stopped_steps c x A s op (n+1)
      exact ⟨0,Nat.zero_le _,h.symm ▸ Path.empty _⟩
    | ask no yes=>exact False.elim (pure s.pc (snapshot x s) no yes op)
    | move e=>
      have head : tick c x A s=edit s e := by rw [tick,op]
      have line : steps c x A s (n+1)=steps c x A (edit s e) n := by
        have h := add_steps c x A s 1 n
        rw [Nat.add_comm 1 n] at h
        exact h.trans (congrArg (fun v=>steps c x A v n) head)
      obtain ⟨t,le,tail⟩ := ih (edit s e)
      exact ⟨t+1,Nat.succ_le_succ le,line.symm ▸ Path.next op tail⟩

end Paper7.CircuitLanguages.Relativized.Counter.Streams
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Streams.path_of_steps
