import Paper7.FinitePrecisionErrorBinaryTrace

/-! Concrete bounded-fan-in implementation of the same shared integer
trace. Every previous word is retained by wiring, never by replaying
the circuit that produced it. -/

namespace Paper7.NumericalPrecision.BinaryTrace
open SharedCircuit WordSimulation BinaryPanel
variable {I : Type} {P n : ℕ}

abbrev Input (I : Type) (P : ℕ) := I×Fin P
abbrev State (n P : ℕ) := Fin n×Fin P
abbrev Context (I : Type) (n P : ℕ) := Input I P⊕State n P

def feed (x : I→BitVec P) (old : Fin n→BitVec P) : Context I n P→Bool :=
  Sum.elim (fun p=>bits (x p.1) p.2) (fun p=>bits (old p.1) p.2)

def trimBlock (w P : ℕ) : Block (Fin P) (Fin P) :=
  (Block.fork (.wire id) (.constant false)).project (fun j=>if j.val<w then .inl j else .inr ())

theorem trimBlock_value (w : ℕ) (b : BitVec P) : (trimBlock w P).run (bits b)=bits (trim w b) := by
  funext j
  by_cases h:j.val<w <;> simp [trimBlock,Block.run,trim,bits,h,j.isLt]

theorem trimBlock_cost (w P : ℕ) : (trimBlock w P).gates=1 := rfl

def shiftBlock {J : Type} (src : Fin P→J) (s : ℕ) : Block J (Fin P) :=
  (Block.fork (.wire src) (.constant false)).project (fun j=>
    if h:j.val+s<P then .inl ⟨j.val+s,h⟩ else .inr ())

theorem shiftBlock_value {J : Type} (src : Fin P→J) (s : ℕ) (a : J→Bool) :
    (shiftBlock src s).run a=bits (bitWord (a∘src) >>> s) := by
  funext j
  simp only [shiftBlock,Block.run_project,Block.run,bits,
    BitVec.getLsbD_ushiftRight]
  split_ifs with h
  · simpa only [Nat.add_comm] using (bitWord_digit (a∘src) ⟨j.val+s,h⟩).symm
  · simpa only [Nat.add_comm] using (BitVec.getLsbD_of_ge (bitWord (a∘src)) _ (Nat.le_of_not_gt h)).symm

theorem shiftBlock_cost {J : Type} (src : Fin P→J) (s : ℕ) : (shiftBlock src s).gates=1 := rfl

def Op.block (g : Op I n) : Block (Context I n P) (Fin P) :=
  match g with
  | .input i=>.wire (fun b=>.inl (i,b))
  | .constant z=>literal P z
  | .ring op i j=>op.block (fun b=>.inr (i,b)) (fun b=>.inr (j,b))
  | .shift i s=>shiftBlock (fun b=>.inr (i,b)) s

theorem Op.block_value (g : Op I n) (x : I→BitVec P) (old : Fin n→BitVec P) :
    (g.block (P:=P)).run (feed x old)=bits (g.word x old) := by
  cases g with
  | input i=>rfl
  | constant z=>exact literal_run z _
  | ring op i j=>
    rw [Op.block,RingOp.block_correct]
    change bits (op.eval (bitWord (bits (old i))) (bitWord (bits (old j))))=_
    rw [bitWord_bits,bitWord_bits];rfl
  | shift i s=>
    rw [Op.block,shiftBlock_value]
    change bits (bitWord (bits (old i)) >>> s)=_
    rw [bitWord_bits];rfl

theorem Op.block_cost (g : Op I n) : (g.block (P:=P)).gates≤gateBudget P+P+1 := by
  cases g with
  | input i=>exact Nat.zero_le _
  | constant z=>simp only [Op.block,literal_cost];omega
  | ring op i j=>exact (word_cost op _ _).trans (by omega)
  | shift i s=>simp only [Op.block,shiftBlock_cost];omega

def Gate.block (g : Gate I P n) : Block (Context I n P) (Fin P) :=
  .seq g.operation.block (trimBlock g.precision P)

theorem Gate.block_value (g : Gate I P n) (x : I→BitVec P) (old : Fin n→BitVec P) :
    g.block.run (feed x old)=bits (g.word x old) := by
  simp only [Gate.block,Block.run,Op.block_value,trimBlock_value,Gate.word]

theorem Gate.block_cost (g : Gate I P n) : g.block.gates≤32*(P+1)^2 := by
  have h:=g.operation.block_cost (P:=P)
  change g.operation.block.gates+(trimBlock g.precision P).gates≤_
  rw [trimBlock_cost]
  unfold gateBudget at h
  nlinarith

def compile : {n : ℕ}→Program (Gate I P) n→Block (Input I P) (State n P)
  | _,.empty=>.wire (fun p=>p.1.elim0)
  | _,.push p g=>.seq (Block.fork (.wire id) (compile p))
    ((Block.fork g.block (.wire Sum.inr)).project
      (fun q=>Fin.cases (.inl q.2) (fun j=>.inr (j,q.2)) q.1))

theorem compile_value (p : Program (Gate I P) n) (x : I→BitVec P) :
    (compile p).run (fun q=>bits (x q.1) q.2)=
      fun q=>bits (p.run (Gate.word x) q.1) q.2 := by
  induction p with
  | empty=>funext q;exact q.1.elim0
  | push p g ih=>
    funext ⟨i,b⟩
    simp only [compile,Block.run,Block.run_project,ih]
    refine Fin.cases ?_ (fun i=>rfl) i
    exact congrFun (g.block_value x (p.run (Gate.word x))) b

theorem compile_cost (p : Program (Gate I P) n) : (compile p).gates≤n*(32*(P+1)^2) := by
  induction p with
  | empty=>simp [compile,Block.gates]
  | @push n p g ih=>
    have h:=g.block_cost
    simp only [compile,Block.gates,Block.gates_project]
    nlinarith

#print axioms Gate.block_value
#print axioms compile_value
#print axioms compile_cost
end Paper7.NumericalPrecision.BinaryTrace
