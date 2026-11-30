import Paper7.WordSimulationPrimitives
import Mathlib.Tactic.Linarith

/-! Reusable executable arrays of signed fixed-width words. Word
operations emit the declared Boolean gates of the underlying AIG;
collecting output words preserves the sharing of each component. -/

namespace Paper7.BinaryPanel

open WordSimulation
open scoped BigOperators

variable {I:Type} {B J:ℕ}
abbrev Code (I:Type) (B:ℕ):=Block I (Fin B)
abbrev Port (J B:ℕ):=Fin J×Fin B

def enc (B:ℕ) (z:ℤ) := bits (BitVec.ofInt B z)

def literal (B:ℕ) (z:ℤ) : Code I B := Block.vector B (fun i=>.constant (enc B z i))

theorem literal_run (z:ℤ) (x:I→Bool) : (literal B z).run x=enc B z := by
  funext j;rw [literal,Block.run_vector];rfl

theorem literal_cost (z:ℤ) : (literal (I:=I) B z).gates=B := by
  rw [literal,Block.gates_vector];change (∑_i:Fin B,1)=B;simp

def arithmetic (op:RingOp) (x y:ℤ) : ℤ := match op with | .add=>x+y | .sub=>x-y | .mul=>x*y

theorem modular (op:RingOp) (x y:ℤ) : op.eval (BitVec.ofInt B x) (BitVec.ofInt B y)=BitVec.ofInt B (arithmetic op x y) := by
  cases op
  · exact (BitVec.ofInt_add ..).symm
  · change (BitVec.ofInt B x)-(BitVec.ofInt B y)=BitVec.ofInt B (x-y)
    rw [Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.sub_eq_add_neg]
  · exact (BitVec.ofInt_mul ..).symm

def bind (op:RingOp) (p q:Code I B) : Code I B := .seq (.fork p q) (op.block Sum.inl Sum.inr)

theorem bind_run (op:RingOp) (p q:Code I B) (x:I→Bool) {a b:ℤ} (ha:p.run x=enc B a) (hb:q.run x=enc B b) :
    (bind op p q).run x=enc B (arithmetic op a b) := by
  change (op.block Sum.inl Sum.inr).run (Sum.elim (p.run x) (q.run x))=_
  rw [RingOp.block_correct]
  change bits (op.eval (bitWord (p.run x)) (bitWord (q.run x)))=_
  rw [ha,hb,enc,enc,bitWord_bits,bitWord_bits,modular];rfl

def gateBudget (B:ℕ):=30*(B+1)^2

theorem word_cost (op:RingOp) (f g:Fin B→I) : (op.block f g).gates≤gateBudget B := by
  apply (RingOp.block_cost ..).trans
  cases op <;> simp only [RingOp.extra,gateBudget] <;> nlinarith

theorem bind_cost (op:RingOp) (p q:Code I B) :
    (bind op p q).gates≤p.gates+q.gates+gateBudget B :=
  Nat.add_le_add_left (word_cost op Sum.inl Sum.inr) _

theorem wire_run (f:Fin B→I) (x:I→Bool) : (Block.wire f).run x=x ∘ f := rfl

def collect : (J:ℕ)→(Fin J→Code I B)→Block I (Port J B)
  | 0,_=>.wire (fun p=>Fin.elim0 p.1)
  | J+1,f=>(Block.fork (f 0) (collect J (fun j=>f j.succ))).project
      (fun p=>Fin.cases (.inl p.2) (fun j=>.inr (j,p.2)) p.1)

theorem collect_run (f:Fin J→Code I B) (x:I→Bool) (i:Fin J) (j:Fin B) :
    (collect J f).run x (i,j)=(f i).run x j := by
  induction J with
  | zero=>exact i.elim0
  | succ J ih=>refine Fin.cases rfl (fun i=>?_) i;exact ih (fun i=>f i.succ) i

theorem collect_cost (f:Fin J→Code I B) : (collect J f).gates=∑i,(f i).gates := by
  induction J with
  | zero=>simp [collect,Block.gates]
  | succ J ih=>rw [collect,Block.gates_project,Block.gates,ih,Fin.sum_univ_succ]

def accumulate : (n:ℕ)→(Fin n→Code I B)→Code I B
  | 0,_=>literal B 0
  | n+1,f=>bind .add (f 0) (accumulate n (fun i=>f i.succ))

theorem sum_run (n:ℕ) (f:Fin n→Code I B) (x:I→Bool) (v:Fin n→ℤ) (h:∀i,(f i).run x=enc B (v i)) :
    (accumulate n f).run x=enc B (∑i,v i) := by
  induction n with
  | zero=>simp [accumulate,literal_run]
  | succ n ih=>rw [accumulate,Fin.sum_univ_succ];exact bind_run .add _ _ _ (h 0) (ih _ _ (fun i=>h i.succ))

theorem sum_cost (n:ℕ) (f:Fin n→Code I B) :
    (accumulate n f).gates≤B+n*gateBudget B+∑i,(f i).gates := by
  induction n with
  | zero=>simp [accumulate,literal_cost]
  | succ n ih=>
    have h:=bind_cost .add (f 0) (accumulate n (fun i=>f i.succ))
    rw [accumulate,Fin.sum_univ_succ,Nat.succ_mul]
    have q:=ih (fun i=>f i.succ);omega

#print axioms bind_run
#print axioms collect_cost
#print axioms sum_run

end Paper7.BinaryPanel
