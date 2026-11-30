import Paper7.AlgebraPermissionPhysicalDecoder

/-! A supplied shared NAND program runs directly on the recovered physical
literal wires. Selected output bits are packed into one target word. -/

namespace Paper7.PermissionBooleanSuffix

open WordSimulation SharedCircuit PermissionPhysicalDecoder
open BinaryPanel (enc gateBudget)
open PermissionBlockCircuit (price)
open PermissionDecoderCircuit (width)
open PermissionBudget (blocks)

variable {I : Type}

def next {n : ℕ} : BoolGate I n → Block (I ⊕ Fin n) Unit
  | .input i => .wire (fun _ => .inl i)
  | .constant b => .constant b
  | .nand i j => .binary (fun a b => !(a && b)) (.inr i) (.inr j)

def emit : {n : ℕ} → Program (BoolGate I) n → Block I (Fin n)
  | _, .empty => .wire Fin.elim0
  | _, .push p g =>
    .seq (.fork (.wire id) (emit p))
      ((Block.fork (next g) (.wire Sum.inr)).project (Fin.cases (.inl ()) Sum.inr))

theorem run {n : ℕ} (p : Program (BoolGate I) n) (x : I → Bool) :
    (emit p).run x = p.run (BoolGate.interpret x) := by
  induction p with
  | empty => funext i; exact i.elim0
  | push p g ih =>
    funext i
    refine Fin.cases ?_ (fun j => congrFun ih j) i
    cases g with
    | input j => rfl
    | constant b => rfl
    | nand j k =>
      change Bool.not ((emit p).run x j && (emit p).run x k) = _
      rw [ih]; rfl

theorem cost {n : ℕ} (p : Program (BoolGate I) n) : (emit p).gates ≤ n := by
  induction p with
  | empty => rfl
  | push p g ih =>
    simp only [emit,Block.gates,Block.gates_project,Nat.zero_add,Nat.add_zero]
    cases g <;> simp [next,Block.gates] <;> omega

def output {n w : ℕ} (p : Program (BoolGate I) n) (slots : Fin w → Option (Fin n)) : Block I (Fin w) :=
  ((Block.fork (emit p) (.constant false)).project
    (fun j => (slots j).elim (.inr ()) Sum.inl))

theorem output_run {n w : ℕ} (p : Program (BoolGate I) n) (slots : Fin w → Option (Fin n))
    (x : I → Bool) (j : Fin w) :
    (output p slots).run x j = (slots j).elim false (p.run (BoolGate.interpret x)) := by
  cases h : slots j with
  | none => simp [output,h]; rfl
  | some i => simp [output,h]; exact congrFun (run p x) i

theorem output_cost {n w : ℕ} (p : Program (BoolGate I) n) (slots : Fin w → Option (Fin n)) :
    (output p slots).gates ≤ n+1 := by
  rw [output,Block.gates_project]
  exact Nat.add_le_add_right (cost p) 1

def packed {p q u w n : ℕ} (hu : 0 < u) (hw : 0 < w) (room : p+width u w (blocks p u) ≤ q)
    (index : I ≃ Fin p) (g : Program (BoolGate I) n) (slots : Fin w → Option (Fin n)) : Block (Fin q) (Fin w) :=
  .seq ((program q p u w hu room).project (fun j => (index j, ⟨0,hw⟩))) (output g slots)

theorem packed_cost {p q u w n : ℕ} (hu : 0 < u) (hw : 0 < w) (room : p+width u w (blocks p u) ≤ q)
    (index : I ≃ Fin p) (g : Program (BoolGate I) n) (slots : Fin w → Option (Fin n)) :
    (packed hu hw room index g slots).gates ≤ q+gateBudget q+blocks p u*price u q + (n+1) := by
  change ((program q p u w hu room).project _).gates + (output g slots).gates ≤ _
  rw [Block.gates_project]
  exact Nat.add_le_add (program_cost ..) (output_cost ..)

theorem packed_run {A : Type} [Fintype A] [DecidableEq A] {p q u w n : ℕ}
    (hu : 0 < u) (hw : 0 < w) (hp : 0 < p) (full : 2*p ≤ q) (room : p+width u w (blocks p u) ≤ q)
    (index : I ≃ Fin p) (own : I → A) [Fintype I] (g : Program (BoolGate I) n)
    (slots : Fin w → Option (Fin n)) (x : I → Bool) (j : Fin w) :
    let a := (PermissionPacking.high q index own x).val
    (packed hu hw room index g slots).run (enc q (a:ℤ)) j = (slots j).elim false (g.run (BoolGate.interpret x)) := by
  let a := (PermissionPacking.high q index own x).val
  have pos := PermissionDecoder.positive full hp index own x
  have legal := (PermissionPacking.quotient q full hp index own x).1
  have bits : ((program q p u w hu room).project (fun i => (index i, (⟨0,hw⟩ : Fin w)))).run (enc q a) = x := by
    funext i
    rw [Block.run_project,program_run q p u w a hu room pos legal]
    have good := PermissionDecoder.digit full hp index own x i
    change ((a-1)/2^p).testBit (index i).val = x i at good
    rw [good]
    cases h : x i <;> simp [enc,WordSimulation.bits,hw]
  exact (congrArg (fun z => (output g slots).run z j) bits).trans (output_run g slots x j)

#print axioms run
#print axioms cost
#print axioms packed_cost
#print axioms packed_run

end Paper7.PermissionBooleanSuffix
