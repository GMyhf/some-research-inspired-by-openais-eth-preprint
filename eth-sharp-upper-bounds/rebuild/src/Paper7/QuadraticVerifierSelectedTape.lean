import Paper7.QuadraticVerifierSelectedCircuit
import Mathlib.Data.Vector.Basic

/-! A sequential bit-list evaluator for the actual cut row circuits.
Reads scan stored bits explicitly, and each gate appends one result.
The counter records real bit-list visits and writes. -/

namespace Paper7.QuadraticVerifier.SelectedTape
open SharedCircuit TruthCNF TruthComposition

def read : List Bool→ℕ→Bool×ℕ
  | [],_ => (false,0)
  | b::_,0 => (b,1)
  | _::bs,k+1 => let r:=read bs k; (r.1,r.2+1)

theorem read_value (bs : List Bool) (i : ℕ) : (read bs i).1=bs[i]?.getD false := by
  induction bs generalizing i with
  | nil=>simp [read]
  | cons b bs ih=>cases i <;> simp [read,ih]

theorem read_cost (bs : List Bool) (i : ℕ) : (read bs i).2≤bs.length := by
  induction bs generalizing i with
  | nil=>simp [read]
  | cons b bs ih=>
    cases i with
    | zero=>simp [read]
    | succ i=>exact Nat.succ_le_succ (ih i)

def readVector (bs : List.Vector Bool n) (i : Fin n) := read bs.val i.val

theorem readVector_value (bs : List.Vector Bool n) (i : Fin n) :
    (readVector bs i).1=bs.get i := by
  rw [readVector,read_value]
  simp [List.Vector.get,bs.property,i.isLt]

theorem readVector_cost (bs : List.Vector Bool n) (i : Fin n) : (readVector bs i).2≤n := by
  simpa only [bs.property] using read_cost bs.val i.val

def table (op : Bool→Bool→Bool) (a b : Bool) : Bool×ℕ :=
  read [op false false,op false true,op true false,op true true]
    (2*a.toNat+b.toNat)

theorem table_value (op : Bool→Bool→Bool) (a b : Bool) : (table op a b).1=op a b := by
  cases a <;> cases b <;> rfl

theorem table_cost (op : Bool→Bool→Bool) (a b : Bool) : (table op a b).2≤4 :=
  read_cost _ _

def gate (g : Gate (Fin w) n) (x : List.Vector Bool w) (old : List.Vector Bool n) : Bool×ℕ :=
  match g with
  | .input i=>readVector x i
  | .constant b=>(b,1)
  | .binary op i j=>
    let a:=readVector old i
    let b:=readVector old j
    let t:=table op a.1 b.1
    (t.1,a.2+b.2+t.2)

theorem gate_value (g : Gate (Fin w) n) (x : List.Vector Bool w) (old : List.Vector Bool n) :
    (gate g x old).1=g.value x.get old.get := by
  cases g <;> simp [gate,Gate.value,table_value,readVector_value]

theorem gate_cost (g : Gate (Fin w) n) (x : List.Vector Bool w) (old : List.Vector Bool n) :
    (gate g x old).2≤w+2*n+4 := by
  cases g with
  | input i=>exact (readVector_cost x i).trans (by omega)
  | constant b=>simp [gate]
  | binary op i j=>
    have a:=readVector_cost old i
    have b:=readVector_cost old j
    have t:=table_cost op (readVector old i).1 (readVector old j).1
    change (readVector old i).2+(readVector old j).2+
      (table op (readVector old i).1 (readVector old j).1).2≤_
    omega

structure Report (n : ℕ) where
  bits : List.Vector Bool n
  visits : ℕ

def run : {n : ℕ}→Program (Gate (Fin w)) n→List.Vector Bool w→Report n
  | _,.empty,_=>⟨List.Vector.nil,0⟩
  | _,.push p g,x=>
    let old:=run p x
    let next:=gate g x old.bits
    ⟨List.Vector.cons next.1 old.bits,old.visits+next.2+1⟩

theorem run_value (p : Program (Gate (Fin w)) n) (x : List.Vector Bool w) :
    (run p x).bits.get=p.run (Gate.value x.get) := by
  induction p with
  | empty=>funext i;exact i.elim0
  | @push n p g ih=>
    funext i;refine Fin.cases ?_ (fun i=>?_) i
    · simp only [run,Program.run,Fin.cases_zero,List.Vector.get_cons_zero,gate_value,ih]
    · simpa only [run,Program.run,Fin.cases_succ,List.Vector.get_cons_succ] using congrFun ih i

theorem run_cost (p : Program (Gate (Fin w)) n) (x : List.Vector Bool w) :
    (run p x).visits≤n*(w+2*n+5) := by
  induction p with
  | empty=>simp [run]
  | @push n p g ih=>
    have gcap:=gate_cost g x (run p x).bits
    change (run p x).visits+(gate g x (run p x).bits).2+1≤_
    nlinarith

def circuit (c : Circuit (Fin w)) (x : List.Vector Bool w) : Bool×ℕ :=
  let r:=run c.body x
  let out:=readVector r.bits c.output
  (out.1,r.visits+out.2)

theorem circuit_value (c : Circuit (Fin w)) (x : List.Vector Bool w) :
    (circuit c x).1=c.eval x.get := by
  simp only [circuit,readVector_value,run_value,Circuit.eval]

theorem circuit_cost (c : Circuit (Fin w)) (x : List.Vector Bool w) :
    (circuit c x).2≤c.length*(w+2*c.length+6) := by
  have a:=run_cost c.body x
  have b:=readVector_cost (run c.body x).bits c.output
  change (run c.body x).visits+(readVector (run c.body x).bits c.output).2≤_
  nlinarith

#print axioms run_value
#print axioms run_cost
#print axioms circuit_value
#print axioms circuit_cost
end Paper7.QuadraticVerifier.SelectedTape
