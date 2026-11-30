import Paper7.WordMultiTapeRelativeCircuit
import Paper7.AlgebraNativeArithmeticSyntax

/-! A shared integer arithmetic program for the actual immutable
Boolean gate file. Each truth-table gate expands into exactly eighteen
public constants, sums, differences and products. Earlier results
remain shared; no private branch, digit read or quotient is present. -/

namespace Paper7.NativeBoolean

open WordSimulation.MultiTape
open WordSimulation.MultiTape.Interpreter

inductive Op where
  | constant (value : Bool)
  | add (x y : ℕ)
  | sub (x y : ℕ)
  | mul (x y : ℕ)
  deriving DecidableEq

def bit {R : Type} [Zero R] [One R] (b : Bool) : R:=if b then 1 else 0

def Op.value {R : Type} [Ring R] (s : ℕ→R) : Op→R
  | .constant b=>bit b
  | .add x y=>s x+s y
  | .sub x y=>s x-s y
  | .mul x y=>s x*s y

def step {R : Type} [Ring R] (s : ℕ→R) (op : Op) : ℕ→R
  | 0=>op.value s
  | n+1=>s n
def run {R : Type} [Ring R] (ops : List Op) (s : ℕ→R) : ℕ→R:=ops.foldl step s

theorem run_append {R : Type} [Ring R] (xs ys : List Op) (s : ℕ→R) :
    run (xs++ys) s=run ys (run xs s):=List.foldl_append

theorem old_value {R : Type} [Ring R] (ops : List Op) (s : ℕ→R) (i : ℕ) :
    run ops s (ops.length+i)=s i := by
  induction ops generalizing s i with
  | nil=>simp [run]
  | cons op ops ih=>
    change run ops (step s op) (ops.length+1+i)=s i
    rw [show ops.length+1+i=ops.length+(i+1) from by omega,ih]
    rfl

def expand (g : RelativeSSA.Gate) : List Op :=
  [.constant true,
   .sub 0 (18*g.x+1),
   .sub 1 (18*g.y+2),
   .mul 1 0,
   .constant (truth g.lut false false),
   .mul 0 1,
   .mul 4 (18*g.y+6),
   .constant (truth g.lut false true),
   .mul 0 1,
   .mul (18*g.x+9) 6,
   .constant (truth g.lut true false),
   .mul 0 1,
   .mul (18*g.x+12) (18*g.y+12),
   .constant (truth g.lut true true),
   .mul 0 1,
   .add 9 6,
   .add 4 1,
   .add 1 0]

theorem expand_length (g : RelativeSSA.Gate) : (expand g).length=18:=rfl

def table {R : Type} [Ring R] (op : Fin 16) (a b : R) : R:=
  (bit (truth op false false)*((1-a)*(1-b))+bit (truth op false true)*((1-a)*b))+
  (bit (truth op true false)*(a*(1-b))+bit (truth op true true)*(a*b))

theorem table_bit {R : Type} [Ring R] (op : Fin 16) (a b : Bool) :
    table op (bit (R:=R) a) (bit b)=bit (truth op a b) := by
  cases a <;> cases b <;> simp [table,bit]

theorem expand_value {R : Type} [Ring R] (g : RelativeSSA.Gate) (s : ℕ→R) :
    run (expand g) s 0=table g.lut (s (18*g.x)) (s (18*g.y)) := by
  simp only [expand,run,List.foldl_cons,List.foldl_nil,step,Op.value,
    Nat.add_succ,Nat.add_zero]
  simp only [bit,table,if_true]

def compile (gs : List RelativeSSA.Gate) : List Op:=gs.flatMap expand

theorem compile_length (gs : List RelativeSSA.Gate) : (compile gs).length=18*gs.length := by
  induction gs with
  | nil=>rfl
  | cons g gs ih=>
    simp only [compile,List.flatMap_cons,List.length_append,expand_length] at ih ⊢
    rw [ih,List.length_cons]
    omega

theorem expand_correct {R : Type} [Ring R] (g : RelativeSSA.Gate) (s : ℕ→R) (bs : List Bool)
    (before : ∀i,s (18*i)=bit (RelativeSSA.peek bs i)) :
    ∀i,run (expand g) s (18*i)=bit (RelativeSSA.peek (RelativeSSA.appendGate bs g) i) := by
  intro i
  cases i with
  | zero=>rw [Nat.mul_zero,expand_value,before,before,table_bit];rfl
  | succ i=>
    have index : 18*(i+1)=(expand g).length+18*i := by rw [expand_length];omega
    rw [index,old_value,before]
    rfl

theorem compile_correct {R : Type} [Ring R] (gs : List RelativeSSA.Gate) (s : ℕ→R) (bs : List Bool)
    (before : ∀i,s (18*i)=bit (RelativeSSA.peek bs i)) :
    ∀i,run (compile gs) s (18*i)=bit (RelativeSSA.peek (RelativeSSA.eval gs bs) i) := by
  induction gs generalizing s bs with
  | nil=>exact before
  | cons g gs ih=>
    change ∀i,run (expand g++compile gs) s (18*i)=_
    rw [run_append]
    exact ih _ _ (expand_correct g s bs before)

#print axioms compile_correct

end Paper7.NativeBoolean
