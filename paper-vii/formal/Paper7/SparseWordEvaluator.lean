import Paper7.SparseWordPorts
import Paper7.TruthBlock

/-! A full-word support evaluator with explicit Boolean gate cost.  The order
of the input coordinates is supplied as data of the circuit construction. -/

namespace Paper7.SparseWordEvaluator

open WordSimulation BinaryPanel SparseWordPorts
open scoped BigOperators

variable {E : Type} {W m : ℕ}

def factor (x : Input E W → Bool) (e : E) : ℕ := if value x e=0 then 1 else value x e

def product : (n : ℕ) → (Fin n → E) → Code (Rails E W) W
  | 0,_ => literal W 1
  | n+1,f => bind .mul (masked (f 0)) (product n (fun i => f i.succ))

theorem product_run (n : ℕ) (f : Fin n → E) (x : Input E W → Bool) :
    (product n f).run (feed x)=enc W (∏ i,factor x (f i)) := by
  induction n with
  | zero => simp [product,literal_run]
  | succ n ih =>
    rw [product,Fin.prod_univ_succ]
    apply bind_run .mul
    · simpa only [factor,Nat.cast_ite,Nat.cast_one] using masked_run x (f 0)
    · exact ih _

theorem product_cost (n : ℕ) (f : Fin n → E) :
    (product (W:=W) n f).gates≤W+n*(gateBudget W+5*W+2) := by
  induction n with
  | zero => simp [product,literal_cost]
  | succ n ih =>
    have hb := bind_cost .mul (masked (f 0)) (product (W:=W) n (fun i => f i.succ))
    rw [masked_cost] at hb
    have hh := ih (fun i => f i.succ)
    change (bind .mul _ _).gates≤_
    nlinarith

def selection (order : Fin m ≃ E) : Block (Rails E W) E :=
  (Block.vector m (fun i => nonzero (order i))).project order.symm

theorem selection_run (order : Fin m ≃ E) (x : Input E W → Bool) :
    (selection order).run (feed x)=fun e => decide (value x e≠0) := by
  funext e
  simp [selection,nonzero_run]

theorem selection_cost (order : Fin m ≃ E) :
    (selection (W:=W) order).gates=m*(2*W+2) := by
  simp [selection,nonzero_cost]

def accept (order : Fin m ≃ E) (c : TruthComposition.Circuit E) : Block (Rails E W) Unit :=
  .seq (selection order) (TruthBlock.circuit c)

theorem accept_run (order : Fin m ≃ E) (c : TruthComposition.Circuit E)
    (x : Input E W → Bool) :
    (accept order c).run (feed x) ()=c.eval (fun e => decide (value x e≠0)) := by
  change (TruthBlock.circuit c).run ((selection order).run (feed x)) ()=_
  rw [selection_run,TruthBlock.circuit_value]

theorem accept_cost (order : Fin m ≃ E) (c : TruthComposition.Circuit E) :
    (accept (W:=W) order c).gates≤m*(2*W+2)+c.length := by
  change (selection order).gates+(TruthBlock.circuit c).gates≤_
  rw [selection_cost]
  exact Nat.add_le_add_left (TruthBlock.circuit_cost c) _

def mask : Block (Unit⊕Fin W) (Fin W) :=
  Block.vector W (fun j => .binary (· && ·) (.inl ()) (.inr j))

theorem mask_run (b : Bool) (z : ℤ) :
    (mask (W:=W)).run (Sum.elim (fun _ => b) (enc W z))=enc W (if b then z else 0) := by
  funext j
  cases b <;> simp [mask,Block.run,bits,enc]

theorem mask_cost : (mask (W:=W)).gates=W := by simp [mask,Block.gates]

def raw (order : Fin m ≃ E) (c : TruthComposition.Circuit E) : Code (Rails E W) W :=
  .seq (.fork (accept order c) (product m order)) mask

def compile (order : Fin m ≃ E) (c : TruthComposition.Circuit E) : Code (Input E W) W :=
  .seq (.fork (.wire id) IntegerCircuit.rails) (raw order c)

variable [Fintype E]

def answer (c : TruthComposition.Circuit E) (x : Input E W → Bool) : ℕ :=
  if c.eval (fun e => decide (value x e≠0)) then ∏ e,factor x e else 0

theorem run (order : Fin m ≃ E) (c : TruthComposition.Circuit E)
    (x : Input E W → Bool) :
    (compile order c).run x=enc W (answer c x) := by
  change (raw order c).run (Sum.elim x (IntegerCircuit.rails.run x))=_
  rw [IntegerCircuit.rail_value]
  change mask.run (Sum.elim ((accept order c).run (feed x)) ((product m order).run (feed x)))=_
  rw [product_run]
  have ha : (accept order c).run (feed x)=(fun _ => c.eval (fun e => decide (value x e≠0))) :=
    funext (fun u => by cases u; exact accept_run order c x)
  rw [ha,mask_run,order.prod_comp (fun e => (factor x e : ℤ))]
  simp only [answer,Nat.cast_ite,Nat.cast_zero,Nat.cast_prod]

omit [Fintype E] in
theorem cost (order : Fin m ≃ E) (c : TruthComposition.Circuit E) :
    (compile (W:=W) order c).gates≤c.length+2*W+2+m*(gateBudget W+7*W+4) := by
  have ha := accept_cost (W:=W) order c
  have hp := product_cost (W:=W) m order
  change 2+((accept order c).gates+(product m order).gates+mask.gates)≤_
  rw [mask_cost]
  nlinarith

#print axioms product_run
#print axioms run
#print axioms cost

end Paper7.SparseWordEvaluator
