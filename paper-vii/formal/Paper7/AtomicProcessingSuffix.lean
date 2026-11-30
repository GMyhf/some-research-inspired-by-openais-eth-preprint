import Paper7.AtomicProcessingLayout
import Paper7.SharedCircuit

/-! The addressed input word and every old Boolean register are wires.
NAND appends the ordinary word polynomial 1-xy, realized by the same
schoolbook word instructions used by the decode banks. -/
namespace Paper7.AtomicProcessing
open WordSimulation SharedCircuit BinaryPanel

abbrev Register (I : Type) (n p : ℕ) := (I ⊕ Fin n) × Fin p

def slotWord {I : Type} {n p : ℕ} (j : I ⊕ Fin n) : Code (Register I n p) p :=
  .wire (fun i => (j,i))

def wordGate {I : Type} {n : ℕ} (p : ℕ) : BoolGate I n → Code (Register I n p) p
  | .input i => slotWord (.inl i)
  | .constant b => BinaryPanel.literal p b.toNat
  | .nand i j => bind .sub (BinaryPanel.literal p 1) (bind .mul (slotWord (.inr i)) (slotWord (.inr j)))

def wires {I : Type} {n : ℕ} (p : ℕ) (raw : I → Bool) (old : Fin n→Bool) :
    Register I n p → Bool := fun a => enc p ((Sum.elim raw old a.1).toNat : ℤ) a.2

theorem read_word {I : Type} {n : ℕ} (p : ℕ) (raw : I→Bool) (old : Fin n→Bool) (j : I ⊕ Fin n) :
    (slotWord j).run (wires p raw old) = enc p ((Sum.elim raw old j).toNat : ℤ) := rfl

theorem word_gate_value {I : Type} {n : ℕ} (p : ℕ) (g : BoolGate I n) (raw : I→Bool) (old : Fin n→Bool) :
    (wordGate p g).run (wires p raw old) = enc p ((g.interpret raw old).toNat : ℤ) := by
  cases g with
  | input i => rfl
  | constant b => exact literal_run _ _
  | nand i j =>
    let hi := read_word p raw old (.inr i)
    let hj := read_word p raw old (.inr j)
    have mul := bind_run .mul _ _ _ hi hj
    have sub := bind_run .sub _ _ _ (literal_run 1 _) mul
    apply sub.trans
    change enc p (1 - (old i).toNat*(old j).toNat : ℤ)=_
    cases h : old i <;> cases k : old j <;> simp [BoolGate.interpret,h,k]

theorem word_gate_cost {I : Type} {n : ℕ} (p : ℕ) (g : BoolGate I n) :
    (wordGate p g).gates ≤ p+2*gateBudget p := by
  cases g with
  | input i => exact Nat.zero_le _
  | constant b => exact (literal_cost _).le.trans (Nat.le_add_right ..)
  | nand i j =>
    have hm := bind_cost .mul (slotWord (I:=I) (p:=p) (.inr i)) (slotWord (.inr j))
    have hs := bind_cost .sub (BinaryPanel.literal p 1) (bind .mul (slotWord (I:=I) (.inr i)) (slotWord (.inr j)))
    change (bind .mul (slotWord (I:=I) (p:=p) (.inr i)) (slotWord (.inr j))).gates ≤ 0+0+gateBudget p at hm
    rw [literal_cost] at hs
    change (bind .sub _ _).gates≤_
    omega

def newPorts {I : Type} {n p : ℕ} (a : Register I (n+1) p) : Register I n p ⊕ Fin p :=
  match a.1 with
  | .inl i => .inl (.inl i,a.2)
  | .inr j => Fin.cases (.inr a.2) (fun k => .inl (.inr k,a.2)) j

def suffix {I : Type} (p : ℕ) : {n : ℕ} → Program (BoolGate I) n → Block (I × Fin p) (Register I n p)
  | _, .empty => .wire (fun p => (Sum.elim id Fin.elim0 p.1,p.2))
  | _, .push prev g => .seq (suffix p prev) ((wordGate p g).retain.project newPorts)

theorem suffix_values {I : Type} {n : ℕ} (p : ℕ) (P : Program (BoolGate I) n) (x : I→Bool) :
    (suffix p P).run (fun a => enc p ((x a.1).toNat : ℤ) a.2) =
      wires p x (P.run (BoolGate.interpret x)) := by
  induction P with
  | empty =>
    funext ⟨j,i⟩; cases j with
    | inl j => rfl
    | inr j => exact j.elim0
  | push prev g ih =>
    change ((wordGate _ _).retain.project newPorts).run ((suffix _ _).run _) = _
    rw [ih]
    funext ⟨j,i⟩
    cases j with
    | inl j => rfl
    | inr j =>
      refine Fin.cases ?_ (fun k => ?_) j
      · exact congrFun (word_gate_value p g x (prev.run (BoolGate.interpret x))) i
      · rfl

theorem suffix_cost {I : Type} {n : ℕ} (p : ℕ) (P : Program (BoolGate I) n) :
    (suffix p P).gates ≤ n*(p+2*gateBudget p) := by
  induction P with
  | empty => simp [suffix,Block.gates]
  | push prev g ih =>
    change (suffix p prev).gates + ((wordGate p g).retain.project newPorts).gates ≤ _
    rw [Block.gates_project,Block.gates_retain,Nat.succ_mul]
    exact Nat.add_le_add ih (word_gate_cost p g)

def parallel {I O : Type} : (n : ℕ) → (Fin n → Block I O) → Block I (Fin n × O)
  | 0,_ => .wire (fun a => a.1.elim0)
  | n+1,f => (.fork (f 0) (parallel n (fun i=>f i.succ)) : Block I _).project
      (fun a => Fin.cases (.inl a.2) (fun j => .inr (j,a.2)) a.1)

theorem parallel_run {I O : Type} (n : ℕ) (f : Fin n→Block I O) (x : I→Bool) (i : Fin n) (j : O) :
    (parallel n f).run x (i,j) = (f i).run x j := by
  induction n with
  | zero => exact i.elim0
  | succ n ih => exact Fin.cases rfl (fun i => ih _ i) i

theorem parallel_cost {I O : Type} (n : ℕ) (f : Fin n→Block I O) :
    (parallel n f).gates = ∑j,(f j).gates := by
  induction n with
  | zero => simp [parallel,Block.gates]
  | succ n ih => rw [parallel,Block.gates_project,Block.gates,ih,Fin.sum_univ_succ]

end Paper7.AtomicProcessing
