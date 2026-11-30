import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Std.Sat.AIG.Basic

/-! Multioutput fan-in-two circuits and a newest-write lookup. Composition wires
outputs once, so an address comparison or an earlier register can have arbitrary
fan-out. The AIG constructor embeds concrete checked AND-inverter graphs. -/

namespace Paper7.WordSimulation

open scoped BigOperators

inductive Block : Type → Type → Type 1 where
  | wire {I O} (f : O → I) : Block I O
  | constant {I} (b : Bool) : Block I Unit
  | binary {I} (op : Bool → Bool → Bool) (i j : I) : Block I Unit
  | seq {I M O} (first : Block I M) (second : Block M O) : Block I O
  | fork {I P Q} (left : Block I P) (right : Block I Q) : Block I (P ⊕ Q)
  | aig {I O} {n : ℕ} (g : Std.Sat.AIG (Fin n)) (inputs : Fin n → I)
      (out : O → g.Ref) : Block I O

namespace Block

variable {I O M N : Type}

def run : {I O : Type} → Block I O → (I → Bool) → O → Bool
  | _, _, .wire f, a => a ∘ f
  | _, _, .constant b, _ => fun _ => b
  | _, _, .binary op i j, a => fun _ => op (a i) (a j)
  | _, _, .seq c d, a => d.run (c.run a)
  | _, _, .fork c d, a => Sum.elim (c.run a) (d.run a)
  | _, _, .aig g inputs ports, a => fun j => Std.Sat.AIG.denote (a ∘ inputs) ⟨g, ports j⟩

def gates : {I O : Type} → Block I O → ℕ
  | _, _, .wire _ => 0
  | _, _, .constant _ => 1
  | _, _, .binary _ _ _ => 1
  | _, _, .seq c d => c.gates + d.gates
  | _, _, .fork c d => c.gates + d.gates
  | _, _, .aig g _ _ => g.decls.size

def project (c : Block I O) (π : N → O) : Block I N := .seq c (.wire π)

def retain (c : Block I O) : Block I (I ⊕ O) := .fork (.wire id) c

def input (i : I) : Block I Unit := .wire (fun _ => i)

def combine (op : Bool → Bool → Bool) (c d : Block I Unit) : Block I Unit :=
  .seq (.fork c d) (.binary op (.inl ()) (.inr ()))

@[simp] theorem run_project (c : Block I O) (π : N → O) (a : I → Bool) (j : N) :
    (c.project π).run a j = c.run a (π j) := rfl
@[simp] theorem gates_project (c : Block I O) (π : N → O) : (c.project π).gates = c.gates := by
  simp [project, gates]
@[simp] theorem run_retain (c : Block I O) (a : I → Bool) :
    c.retain.run a = Sum.elim a (c.run a) := rfl
@[simp] theorem gates_retain (c : Block I O) : c.retain.gates = c.gates := by simp [retain, gates]
@[simp] theorem run_input (i : I) (a : I → Bool) : (input i).run a () = a i := rfl
@[simp] theorem gates_input (i : I) : (input i).gates = 0 := rfl
@[simp] theorem run_combine (op : Bool → Bool → Bool) (c d : Block I Unit) (a : I → Bool) :
    (combine op c d).run a () = op (c.run a ()) (d.run a ()) := rfl
@[simp] theorem gates_combine (op : Bool → Bool → Bool) (c d : Block I Unit) :
    (combine op c d).gates = c.gates + d.gates + 1 := rfl

/-- A vector of components from the same input wires. Each component is built once. -/
def vector : (n : ℕ) → (Fin n → Block I Unit) → Block I (Fin n)
  | 0, _ => .wire Fin.elim0
  | n+1, f => (Block.fork (f 0) (vector n fun i => f i.succ)).project
      (Fin.cases (.inl ()) Sum.inr)

@[simp] theorem run_vector (n : ℕ) (f : Fin n → Block I Unit) (a : I → Bool) (j : Fin n) :
    (vector n f).run a j = (f j).run a () := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · exact ih (fun u => f u.succ) i

@[simp] theorem gates_vector (n : ℕ) (f : Fin n → Block I Unit) :
    (vector n f).gates = ∑ i, (f i).gates := by
  induction n with
  | zero => simp [vector, gates]
  | succ n ih => rw [vector, gates_project, gates, ih, Fin.sum_univ_succ]

/-- A shared raw control wire selects between two raw data wires using three gates. -/
def mux (c t e : I) : Block I Unit :=
  combine (· || ·) (.binary (· && ·) c t) (.binary (fun a b => !a && b) c e)

@[simp] theorem run_mux (c t e : I) (a : I → Bool) :
    (mux c t e).run a () = if a c then a t else a e := by
  cases h : a c <;> simp [mux, run, h]

@[simp] theorem gates_mux (c t e : I) : (mux c t e).gates = 3 := rfl

/-- The condition is already present as a wire and is shared across its word. -/
def muxVector (c : I) (t e : Fin p → I) : Block I (Fin p) :=
  vector p fun j => mux c (t j) (e j)

@[simp] theorem run_muxVector (c : I) (t e : Fin p → I) (a : I → Bool) (j : Fin p) :
    (muxVector c t e).run a j = if a c then a (t j) else a (e j) := by simp [muxVector]

@[simp] theorem gates_muxVector (c : I) (t e : Fin p → I) : (muxVector c t e).gates = 3*p := by
  simp [muxVector, Nat.mul_comm]

/-- A word comparator uses one equality gate and one AND per bit. -/
def equal : (p : ℕ) → (Fin p → I) → (Fin p → I) → Block I Unit
  | 0, _, _ => .constant true
  | p+1, u, v => combine (· && ·) (.binary (· == ·) (u 0) (v 0))
      (equal p (fun i => u i.succ) (fun i => v i.succ))

@[simp] theorem run_equal (p : ℕ) (u v : Fin p → I) (a : I → Bool) :
    (equal p u v).run a () = decide (∀ i, a (u i) = a (v i)) := by
  induction p with
  | zero => simp [equal, run]
  | succ p ih =>
    simp only [equal, run_combine, run, ih, Fin.forall_fin_succ]
    cases a (u 0) <;> cases a (v 0) <;> simp

@[simp] theorem gates_equal (p : ℕ) (u v : Fin p → I) : (equal p u v).gates = 2*p+1 := by
  induction p with
  | zero => rfl
  | succ p ih => simp only [equal, gates_combine, gates, ih]; omega

end Block

inductive CellPort (p : ℕ) where
  | live
  | key (i : Fin p)
  | value (i : Fin p)
  deriving DecidableEq

abbrev Word (p : ℕ) := Fin p → Bool
abbrev Cell (p : ℕ) := CellPort p → Bool

/-- The head is the most recent record. Disabled writes do not mask older values. -/
def lookup (q fallback : Word p) : (m : ℕ) → (Fin m → Cell p) → Word p
  | 0, _ => fallback
  | m+1, cells => if cells 0 .live && decide (∀ i, q i = cells 0 (.key i)) then
      fun i => cells 0 (.value i)
    else lookup q fallback m fun j => cells j.succ

/-- Build the actual search through earlier writes and the initialized records.
The earlier lookup and the condition are each evaluated once in the DAG. -/
def search {I : Type} (q fallback : Fin p → I) : (m : ℕ) →
    (Fin m → CellPort p → I) → Block I (Fin p)
  | 0, _ => .wire fallback
  | m+1, cells =>
    let detected := Block.combine (· && ·) (Block.input (cells 0 .live))
      (Block.equal p q (fun i => cells 0 (.key i)))
    let older := search q fallback m fun j => cells j.succ
    .seq (.fork (.fork detected (.wire (fun i => cells 0 (.value i)))) older)
      (Block.muxVector (.inl (.inl ())) (fun i => .inl (.inr i)) Sum.inr)

@[simp] theorem search_correct {I : Type} (q fallback : Fin p → I) (m : ℕ)
    (cells : Fin m → CellPort p → I) (a : I → Bool) (j : Fin p) :
    (search q fallback m cells).run a j = lookup (a ∘ q) (a ∘ fallback) m
      (fun i => a ∘ cells i) j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [search, Block.run, Block.run_muxVector, Sum.elim_inl, Sum.elim_inr,
      Block.run_combine, Block.run_input, Block.run_equal, lookup, Function.comp_apply, ih]
    split <;> rfl

@[simp] theorem search_gates {I : Type} (q fallback : Fin p → I) (m : ℕ)
    (cells : Fin m → CellPort p → I) : (search q fallback m cells).gates = m*(5*p+2) := by
  induction m with
  | zero => simp [search, Block.gates]
  | succ m ih =>
    simp only [search, Block.gates, Block.gates_combine, Block.gates_input, Block.gates_equal,
      Block.gates_muxVector, ih]
    ring

end Paper7.WordSimulation

#print axioms Paper7.WordSimulation.Block.run_vector
#print axioms Paper7.WordSimulation.Block.gates_vector
#print axioms Paper7.WordSimulation.Block.run_muxVector
#print axioms Paper7.WordSimulation.Block.gates_muxVector
#print axioms Paper7.WordSimulation.Block.run_equal
#print axioms Paper7.WordSimulation.Block.gates_equal
#print axioms Paper7.WordSimulation.search_correct
#print axioms Paper7.WordSimulation.search_gates
