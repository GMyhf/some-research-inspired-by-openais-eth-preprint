import P6C1DualRailCompiler
import Mathlib.Data.Fintype.Prod

/-!
# Exact shared-DAG size for Paper 6 Proposition C1

The source is a topologically ordered Boolean circuit; a gate may read the same
earlier node more than once and an earlier node can have arbitrary fan-out.
The quantity `Compiled.slots` measures the actual indexed arithmetic code,
not the size of any expression tree formed by unfolding its register reads.

The raw input table is prepared once with a bijective schedule of signed
coordinates. Thereafter a raw reference reads the saved vector, not the native
probe again. Constants and aliases are not counted as scalar gates.
-/

namespace Paper6.C1

set_option autoImplicit false
set_option warningAsError true

variable {J : Type*} {n : Nat}

/-- Only AND contributes new arithmetic code. -/
def andCharge : BoolGate J n → Nat
  | .conj _ _ => 1
  | _ => 0

/-- The Boolean AND/NOT gate count, excluding input and constant sources. -/
def logicCharge : BoolGate J n → Nat
  | .conj _ _ => 1
  | .neg _ => 1
  | _ => 0

def andCount : {n : Nat} → BoolCircuit J n → Nat
  | _, .nil => 0
  | _, .snoc C g => andCount C + andCharge g

def logicCount : {n : Nat} → BoolCircuit J n → Nat
  | _, .nil => 0
  | _, .snoc C g => logicCount C + logicCharge g

theorem andCount_le_logicCount (C : BoolCircuit J n) :
    andCount C ≤ logicCount C := by
  induction C with
  | nil => simp [andCount, logicCount]
  | snoc C g ih =>
    exact Nat.add_le_add ih
      (show andCharge g ≤ logicCharge g by cases g <;> simp [andCharge, logicCharge])

theorem logicCount_le_nodes (C : BoolCircuit J n) : logicCount C ≤ n := by
  induction C with
  | nil => simp [logicCount]
  | snoc C g ih =>
    exact Nat.add_le_add ih (show logicCharge g ≤ 1 by cases g <;> simp [logicCharge])

/-- Exact binary-gate count of the produced, shared arithmetic DAG. -/
theorem compile_slots (C : BoolCircuit J n) : (compile C).slots = 3 * andCount C := by
  induction C with
  | nil => rfl
  | snoc C g ih =>
    cases g <;> simp [Compiled.step, Compiled.reuse, Compiled.appendAnd, andCount, andCharge, ih,
      Nat.mul_add]

def mulCharge : ArithGate J n → Nat
  | .add _ _ => 0
  | .mul _ _ => 1

def addCharge : ArithGate J n → Nat
  | .add _ _ => 1
  | .mul _ _ => 0

def mulCount : {n : Nat} → ArithCircuit J n → Nat
  | _, .nil => 0
  | _, .snoc C g => mulCount C + mulCharge g

def addCount : {n : Nat} → ArithCircuit J n → Nat
  | _, .nil => 0
  | _, .snoc C g => addCount C + addCharge g

theorem arithmetic_counts_total (C : ArithCircuit J n) : mulCount C + addCount C = n := by
  induction C with
  | nil => rfl
  | snoc C g ih =>
    cases g <;> simp only [mulCount, addCount, mulCharge, addCharge] <;> omega

theorem compile_mul_count (C : BoolCircuit J n) : mulCount (compile C).code = 2 * andCount C := by
  induction C with
  | nil => rfl
  | snoc C g ih =>
    cases g <;> simp only [compile_snoc, Compiled.step, Compiled.reuse, Compiled.appendAnd,
      mulCount, mulCharge, andCount, andCharge, ih] <;> omega

theorem compile_add_count (C : BoolCircuit J n) : addCount (compile C).code = andCount C := by
  induction C with
  | nil => rfl
  | snoc C g ih =>
    cases g <;> simp only [compile_snoc, Compiled.step, Compiled.reuse, Compiled.appendAnd,
      addCount, addCharge, andCount, andCharge, ih] <;> omega

section Raw

variable {A : Type*} {m : Nat}

/-- A concrete ordered list of raw lookups: a key contains its switch and rail. -/
def rawKeyStream (order : J × Bool ≃ Fin m) : Vector (J × Bool) m :=
  Vector.ofFn order.symm

/-- The finite preload executes the lookup function once at each emitted key. -/
def preloadRails (query : J × Bool → A) (order : J × Bool ≃ Fin m) : Vector A m :=
  (rawKeyStream order).map query

/-- Live raw references resolve into the preloaded tape, not back into `query`. -/
def readCachedRail (order : J × Bool ≃ Fin m) (tape : Vector A m) (key : J × Bool) : A :=
  tape.get (order key)

theorem rawKeyStream_at (order : J × Bool ≃ Fin m) (i : Fin m) :
    (rawKeyStream order).get i = order.symm i := by
  simp [rawKeyStream, Vector.get]

theorem rawKeyStream_bijective (order : J × Bool ≃ Fin m) :
    Function.Bijective (rawKeyStream order).get := by
  have h : (rawKeyStream order).get = (order.symm : Fin m → J × Bool) :=
    funext (rawKeyStream_at order)
  rw [h]
  exact order.symm.bijective

theorem rawKeyStream_size (order : J × Bool ≃ Fin m) :
    (rawKeyStream order).toArray.size = m := by simp

theorem readCachedRail_preload (query : J × Bool → A) (order : J × Bool ≃ Fin m)
    (key : J × Bool) : readCachedRail order (preloadRails query order) key = query key := by
  simp [readCachedRail, preloadRails, rawKeyStream, Vector.get]

theorem rawKeyStream_two_reads_per_switch [Fintype J] (order : J × Bool ≃ Fin m) :
    (rawKeyStream order).toArray.size = 2 * Fintype.card J := by
  rw [rawKeyStream_size]
  simpa [Fintype.card_prod, Nat.mul_comm] using (Fintype.card_congr order).symm

end Raw

/-- One charge per original rail acquisition and one per produced binary gate. -/
def compileWork [Fintype J] (C : BoolCircuit J n) : Nat :=
  Fintype.card (J × Bool) + (compile C).slots

theorem compile_work_exact [Fintype J] (C : BoolCircuit J n) :
    compileWork C = 2 * Fintype.card J + 3 * andCount C := by
  simp [compileWork, compile_slots, Fintype.card_prod, Nat.mul_comm]

/-- A version of the bound with the actual chosen preload stream attached. -/
theorem compile_work_with_preload [Fintype J] {m : Nat} (order : J × Bool ≃ Fin m)
    (C : BoolCircuit J n) :
    (rawKeyStream order).toArray.size + (compile C).slots = compileWork C := by
  rw [rawKeyStream_two_reads_per_switch, compile_slots, compile_work_exact]

/-- The user-visible `2N+3S` count, with `S` excluding the source nodes. -/
theorem compile_work_bound [Fintype J] (C : BoolCircuit J n) :
    compileWork C ≤ 2 * Fintype.card J + 3 * logicCount C := by
  rw [compile_work_exact]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (andCount_le_logicCount C)) _

theorem compile_work_linear [Fintype J] (C : BoolCircuit J n) :
    compileWork C ≤ 3 * (Fintype.card J + logicCount C) := by
  have h := compile_work_bound C
  omega

section Execution

variable {R : Type*} [Semiring R]

/-- A one-pass evaluator: compute the prefix once, read only its stored
registers to evaluate the fresh gate, and append just that gate's value. -/
def runRegisters (raw : J → Bool → R) :
    {n : Nat} → ArithCircuit J n → Vector R n
  | _, .nil => ⟨#[], rfl⟩
  | _, .snoc P g =>
      let regs := runRegisters raw P
      regs.push (g.eval raw regs.get)

omit [Semiring R] in
private theorem get_push_final {m : Nat} (a : Vector R m) (x : R) :
    (a.push x).get (Fin.last m) = x := by
  exact Vector.getElem_push_eq

omit [Semiring R] in
private theorem get_push_prior {m : Nat} (a : Vector R m) (x : R) (i : Fin m) :
    (a.push x).get i.castSucc = a.get i := by
  exact Vector.getElem_push_lt i.isLt

theorem runRegisters_values (raw : J → Bool → R) (C : ArithCircuit J n) :
    (runRegisters raw C).get = C.eval raw := by
  induction C with
  | nil => funext i; exact Fin.elim0 i
  | @snoc k C g ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [runRegisters, get_push_final, ih]
      simp [ArithCircuit.eval]
    · rw [runRegisters, get_push_prior]
      simpa [ArithCircuit.eval] using congrFun ih j

/-- The compiled DAG reads a preloaded table; each producer is evaluated
once and logical outputs merely read their retained pair of addresses. -/
def runPreloaded {m : Nat} (C : BoolCircuit J n) (order : J × Bool ≃ Fin m)
    (query : J × Bool → R) (i : Fin n) : R × R :=
  let saved := preloadRails query order
  let raw := fun j b => readCachedRail order saved (j,b)
  let artifact := compile C
  let regs := runRegisters raw artifact.code
  let output := artifact.ports i
  (output.1.eval raw regs.get, output.2.eval raw regs.get)

theorem run_preloaded_eq_read {m : Nat} (C : BoolCircuit J n) (order : J × Bool ≃ Fin m)
    (query : J × Bool → R) (i : Fin n) :
    runPreloaded C order query i = (compile C).read (fun j b => query (j,b)) i := by
  have hr : (fun j b => readCachedRail order (preloadRails query order) (j,b)) =
      fun j b => query (j,b) := by
    funext j b
    exact readCachedRail_preload query order (j,b)
  simp only [runPreloaded, runRegisters_values, hr, Compiled.read]

/-- Exact correctness and size for one retained, preloaded execution
artifact. The size charges only raw evaluations and binary scalar gates. -/
theorem run_preloaded_correct_and_cost [Fintype J] {m : Nat} (C : BoolCircuit J n)
    (order : J × Bool ≃ Fin m) (query : J × Bool → R) (bits : J → Bool)
    (hquery : ∀ j, (query (j,true), query (j,false)) = bitPair (R:=R) (bits j)) (i : Fin n) :
    runPreloaded C order query i = bitPair (C.eval bits i) ∧
      (rawKeyStream order).toArray.size + (compile C).slots ≤ 2 * Fintype.card J + 3 * logicCount C := by
  rw [run_preloaded_eq_read, compile_work_with_preload]
  exact ⟨compile_correct C bits (fun j b => query (j,b)) hquery i, compile_work_bound C⟩

end Execution

#print axioms andCount_le_logicCount
#print axioms logicCount_le_nodes
#print axioms compile_slots
#print axioms arithmetic_counts_total
#print axioms compile_mul_count
#print axioms compile_add_count
#print axioms rawKeyStream_bijective
#print axioms rawKeyStream_two_reads_per_switch
#print axioms readCachedRail_preload
#print axioms compile_work_exact
#print axioms compile_work_with_preload
#print axioms compile_work_bound
#print axioms compile_work_linear
#print axioms runRegisters_values
#print axioms run_preloaded_eq_read
#print axioms run_preloaded_correct_and_cost

end Paper6.C1
