import SharpFlowerFirstMin

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Paper7.NativeDfsLeaf.MaskFile (choose)

structure Position where
  width : ℕ
  code : ℕ
  radixPower : ℕ
  rows : Word
  pos : 0 < radixPower
  range : code < radixPower

def Position.input (x : Position) : Word :=
  pair (tally x.width) (pair (tally x.code) (pair (tally x.radixPower) x.rows))

def Position.ordinal (x : Position) : ℕ := x.width * x.radixPower + x.code

def Position.next (x : Position) : Position :=
  if h : x.code+1 < x.radixPower then
    ⟨x.width,x.code+1,x.radixPower,x.rows,x.pos,h⟩
  else ⟨x.width+1,0,x.radixPower,x.rows,x.pos,x.pos⟩

theorem next_ordinal (x : Position) : x.next.ordinal = x.ordinal+1 := by
  by_cases h : x.code+1 < x.radixPower
  · simp [Position.next,Position.ordinal,h,Nat.add_assoc]
  · have eq : x.code+1=x.radixPower := by have := x.range; omega
    simp [Position.next,Position.ordinal,Nat.succ_mul,Nat.add_assoc,eq]

theorem ordinal_split (x : Position) :
    x.ordinal / x.radixPower=x.width ∧ x.ordinal%x.radixPower=x.code := by
  constructor
  · rw [Position.ordinal,Nat.mul_comm x.width,Nat.mul_add_div x.pos,Nat.div_eq_of_lt x.range]
    simp
  · rw [Position.ordinal,Nat.mul_comm x.width]
    simp [Nat.add_comm,Nat.mod_eq_of_lt x.range]

/-- One physical odometer increment. No physical counter or row word is
read without being in the source word. In particular the width carry is not supplied. -/
theorem actual_next_position :
    Prints Position.input (fun x => x.next.input) := by
  let src := Position.input
  have c : Prints src (fun x => tally x.width) := fst_ _ _
  have more : Prints src (fun x => pair (tally x.code) (pair (tally x.radixPower) x.rows)) := snd_ _ _
  have q := more.first.successor
  have cap := more.second.first
  have tail_ := more.second
  have yes := c.both (q.both tail_)
  have no := c.successor.both ((constant src (tally 0)).both tail_)
  have test : Prints src (fun x => [decide (x.code+1<x.radixPower)]) := by
    apply ((q.both cap).then_ (lessThan _ _)).congr
    intro x
    simp [tally]
  apply (choose test yes no).congr
  intro x
  by_cases g : x.code+1<x.radixPower <;> simp [Position.next,Position.input,g]

def positionPower (x : Term 1) : ℕ → Term 1
  | 0 => .constant 1
  | d+1 => (positionPower x d).times x

theorem position_power_eval (x : Term 1) (v : Fin 1 → ℕ) (d : ℕ) :
    (positionPower x d).eval v = x.eval v ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [positionPower,Term.times_value,ih,pow_succ]

def initialPosition (k n : ℕ) (rows : Word) : Position :=
  ⟨0,0,(n+1)^k,rows,Nat.pow_pos (by omega),Nat.pow_pos (by omega)⟩

/-- Initialize from the actual unary number of literal slots and row word.
In the source this number is 2n and the computed radix count is (2n+1)^k. -/
theorem actual_initial_position (k : ℕ) :
    Prints (fun x : ℕ × Word => pair (tally x.1) x.2)
      (fun x => (initialPosition k x.1 x.2).input) := by
  let src := fun x : ℕ × Word => pair (tally x.1) x.2
  have lit : Prints src (fun x=>tally x.1) := fst_ _ _
  have rows : Prints src Prod.snd := snd_ _ _
  have rad : Prints src (fun x=>tally ((x.1+1)^k)) := by
    apply (Files.term src (by decide : 1≤252) (fun x (_ : Fin 1)=>x.1)
      (fun _=>lit) (positionPower ((Term.var 0).plus (.constant 1)) k)).congr
    intro x
    rw [position_power_eval]; rfl
  exact (constant src (tally 0)).both ((constant src (tally 0)).both (rad.both rows))

#print axioms actual_initial_position
#print axioms next_ordinal
#print axioms ordinal_split
#print axioms actual_next_position
end ETHSharpOuter.SparseDfs.Flower






