import Paper7.CircuitOracleWidthReaderHead
import Paper7.CircuitLanguageBoundedNumeral

/-! Decode an actual binary digit into the unary head position used by
the circuit emitter. Double the current value by a restoring copy and
a move, advance the real input, and decrease the remaining width. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.WidthReader
open Preparation Control WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def store (v h : ℕ) : Store Bool 13 := ⟨regs v h,[]⟩
def twice : Stmt Bool 13 := .seq (copyAdd 10 9 5) (move 9 10)

theorem doubled (v h : ℕ) : Does twice (store v h) (10*v+3) (store (2*v) h) := by
  let s:=store v h
  let t:=s.set 9 (s.reg 9+s.reg 10)
  have C:=Stmt.copied s (10:Fin 13) 9 5 (by decide) (by decide) (by decide) (show s.reg 5=0 from rfl)
  have M:=Stmt.moved t (9:Fin 13) 10 (by decide)
  have eq : (t.set 9 0).set 10 (t.reg 10+t.reg 9)=store (2*v) h := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [s,t,store,regs,Store.set,update,two_mul]
    · rfl
  rw [eq] at M
  have end_ := Does.seq C M
  have scratch : t.reg 9=v := by simp +decide [s,t,store,regs,Store.set,update]
  rw [scratch] at end_
  exact (show (7*v+2)+(3*v+1)=10*v+3 by omega) ▸ end_

def collect (s : Snap 13) : Micro 13 := ⟨.right,fun i=>if i=12 then .left else if i=10 ∧ s.value=true then .right else .stay,none⟩
def body : Piece 13 := (Piece.arith twice).thenDo (.ofCode (single collect))
def more (s : Snap 13) := !(s.zero 12)
def word : Piece 13 := loopPiece more body

theorem digit (l tail : Word) (A : Word→Bool) (b : Bool) (v h : ℕ) :
    let x:=Fields.word (l++b::tail)
    Runs body x A (data l.length v (h+1)) (data (l.length+1) (2*v+b.toNat) h) (10*v+5) := by
  let x:=Fields.word (l++b::tail)
  let s:=data l.length (2*v) (h+1)
  have H:=actual collect x A s
  have end_ : effect (collect (snapshot x (s.atPC (0:Fin 2)))) s=data (l.length+1) (2*v+b.toNat) h := by
    unfold s x
    simp [effect,collect,snapshot,data,Data.atPC,Tagged.at_first,Move.int,Move.code,displacement]
    funext i;fin_cases i <;> cases b <;> simp +decide [regs,Move.nat]
  rw [end_] at H
  have D:=run_arith x A (l.length:ℤ) (doubled v (h+1))
  exact (show 10*v+3+1+1=10*v+5 by omega) ▸ run_join D H

def partValue (v : Word) (j : ℕ) := Bounded.value (v.take j) 0
theorem prefix_le (v : Word) (j : ℕ) : partValue v j≤Bounded.value v 0 := by
  have split : Bounded.value v 0=Bounded.value (v.drop j) (partValue v j) := by
    simp only [partValue,Bounded.value]
    rw [←List.foldl_append,List.take_append_drop]
  rw [split,Bounded.shifted]
  have enough:=Nat.le_mul_of_pos_right (partValue v j) (Nat.two_pow_pos (v.drop j).length)
  omega

theorem prefix_succ (v : Word) (j : ℕ) (hi : j<v.length) :
    partValue v (j+1)=2*partValue v j+v[j].toNat := by
  simp only [partValue,Bounded.value,List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,List.foldl_nil]

end Paper7.CircuitLanguages.Relativized.Counter.WidthReader
#print axioms Paper7.CircuitLanguages.Relativized.Counter.WidthReader.digit
