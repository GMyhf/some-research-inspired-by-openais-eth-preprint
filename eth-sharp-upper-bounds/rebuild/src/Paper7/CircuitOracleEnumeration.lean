import Paper7.CircuitOracleMachine
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Nat.Pairing

/-! Effective enumeration of the entire finite oracle transition
table, both head actions at each ask, the query tape and controls.
Every machine is revisited above every prescribed stage. -/

namespace Paper7.CircuitLanguages.Relativized
open WordSimulation.MultiTape

instance : Encodable (Action q k 2) := Encodable.ofLeftInverse
  (fun a => (a.register,a.write,a.move))
  (fun t => ⟨t.1,t.2.1,t.2.2⟩) (fun _ => rfl)

instance : Encodable (Command q k) := Encodable.ofLeftInverse
  (fun c => match c with
    | .halt => Sum.inl ()
    | .localOp a => Sum.inr (Sum.inl a)
    | .ask a b => Sum.inr (Sum.inr (a,b)))
  (fun c => match c with
    | .inl _ => .halt
    | .inr (.inl a) => .localOp a
    | .inr (.inr (a,b)) => .ask a b) (fun c => by cases c <;> rfl)

instance : Encodable (Machine q k) := Encodable.ofLeftInverse
  (fun M => ((fun i : Fin (2^(q+k*2)) => M.table[i]),(⟨M.port,M.separate⟩ : {j : Fin k // j.val≠0}),M.control,M.accept))
  (fun p => ⟨Vector.ofFn p.1,p.2.1.val,p.2.1.property,p.2.2.1,p.2.2.2⟩)
  (fun M => by
    obtain ⟨tab,j,h,c,a⟩ := M
    dsimp only
    have eq : Vector.ofFn (fun i : Fin (2^(q+k*2)) => tab[i])=tab := Vector.ext (fun _ _ => by simp)
    rw [eq])

abbrev Packed := (q : ℕ)×(k : ℕ)×Machine q k

def trivialMachine : Machine 1 2 where
  table := Vector.replicate _ .halt
  port := 1
  separate := by decide
  control _ := false
  accept := 0

def schedule (s : ℕ) : Packed :=
  (Encodable.decode (α:=Packed) (Nat.unpair s).1).getD ⟨1,2,trivialMachine⟩

theorem fair (M : Packed) (cutoff : ℕ) : ∃s,cutoff≤s ∧ schedule s=M := by
  refine ⟨Nat.pair (Encodable.encode M) cutoff,Nat.right_le_pair ..,?_⟩
  simp [schedule]

end Paper7.CircuitLanguages.Relativized
#print axioms Paper7.CircuitLanguages.Relativized.fair
