import Paper7.TruthComposition
import Paper7.WordSimulation

namespace Paper7.TruthBlock

open SharedCircuit TruthCNF WordSimulation

variable {I : Type} {n : ℕ}

def gate (g : Gate I n) : Block (I⊕Fin n) Unit := match g with
  | .input i => .wire (fun _ => .inl i)
  | .constant b => .constant b
  | .binary op i j => .binary op (.inr i) (.inr j)

theorem gate_value (g : Gate I n) (x : I → Bool) (old : Fin n → Bool) :
    (gate g).run (Sum.elim x old) ()=g.value x old := by cases g <;> rfl

theorem gate_cost (g : Gate I n) : (gate g).gates≤1 := by cases g <;> simp [gate,Block.gates]

def step (g : Gate I n) : Block (I⊕Fin n) (Fin (n+1)) :=
  (Block.fork (gate g) (.wire Sum.inr)).project (Fin.cases (.inl ()) Sum.inr)

def program : {n : ℕ} → Program (Gate I) n → Block I (Fin n)
  | _,.empty => .wire (fun i => i.elim0)
  | _,.push p g => .seq (.fork (.wire id) (program p)) (step g)

theorem program_value (p : Program (Gate I) n) (x : I → Bool) :
    (program p).run x=p.run (Gate.value x) := by
  induction p with
  | empty => funext i; exact i.elim0
  | push p g ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [program,Block.run,step,Block.run_project,ih,Function.comp_id,Fin.cases_zero,
        Sum.elim_inl,Program.run]
      exact gate_value g x _
    · simp [program,Block.run,step,Block.project,ih,Program.run]

theorem program_cost (p : Program (Gate I) n) : (program p).gates≤n := by
  induction p with
  | empty => rfl
  | push p g ih =>
    have hh := gate_cost g
    simp only [program,Block.gates,step,Block.gates_project,zero_add]
    omega

def circuit (c : TruthComposition.Circuit I) : Block I Unit := (program c.body).project (fun _ => c.output)

theorem circuit_value (c : TruthComposition.Circuit I) (x : I → Bool) :
    (circuit c).run x ()=c.eval x := by rw [circuit,Block.run_project,program_value]; rfl

theorem circuit_cost (c : TruthComposition.Circuit I) : (circuit c).gates≤c.length := by
  simpa only [circuit,Block.gates_project] using program_cost c.body

#print axioms program_value
#print axioms circuit_value
#print axioms circuit_cost

end Paper7.TruthBlock
