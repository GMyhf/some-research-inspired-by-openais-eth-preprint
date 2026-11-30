import Paper7.FeatureContexts
import Mathlib.Tactic.Linarith

/-! Forward direct-access bit-table algorithm for supports and overlaps.
The cost records coordinate reads and writes for the actual data computed. -/

namespace Paper7.FeaturePass

open SharedCircuit FeatureContexts
open scoped BigOperators

structure Access (α : Type) where
  value : α
  touches : ℕ

def Access.pure {α : Type} (x : α) : Access α := ⟨x,0⟩

def Access.read (x : Bool) : Access Bool := ⟨x,1⟩

def Access.bind {α β : Type} (c : Access α) (f : α→Access β) : Access β :=
  let d := f c.value
  ⟨d.value,c.touches+d.touches⟩

/-- Materialize one full row. Each request is executed once per coordinate
and its result writes the specified number of Boolean cells. -/
def Access.row {B α : Type} [Fintype B] (writes : ℕ) (f : B→Access α) : Access (B→α) :=
  ⟨fun b=>(f b).value,∑b,((f b).touches+writes)⟩

theorem Access.row_bound {B α : Type} [Fintype B] (writes D : ℕ) (f : B→Access α)
    (h : ∀b,(f b).touches≤D) : (row writes f).touches≤Fintype.card B*(D+writes) := by
  calc
    _≤∑_b : B,(D+writes) := Finset.sum_le_sum (fun b _=>Nat.add_le_add_right (h b) _)
    _=_ := by simp

variable {B : Type} [Fintype B] [DecidableEq B]

abbrev Bits (B : Type) (n : ℕ) := Fin n→B→Bool

structure PairBits (B : Type) (n : ℕ) where
  support : Bits B n
  overlap : Bits B n

def PairBits.tail {n : ℕ} (F : PairBits B (n+1)) : PairBits B n :=
  ⟨fun i=>F.support i.succ,fun i=>F.overlap i.succ⟩

def binaryCell (u v : Bool) (product : Bool) : Access (Bool×Bool) :=
  (Access.read u).bind fun x=>(Access.read v).bind fun y=>Access.pure (x||y,product&&(x&&y))

def gateCell {n : ℕ} (g : Gate B n) (old : Bits B n) (z : B) : Access (Bool×Bool) :=
  match g with
  | .constant => Access.pure (false,false)
  | .input i => Access.pure (decide (z=i),false)
  | .affine a b => binaryCell (old a z) (old b z) false
  | .bilinear a b => binaryCell (old a z) (old b z) true

def forward : {n : ℕ}→Program (Gate B) n→Access (PairBits B n)
  | _,.empty => Access.pure ⟨Fin.elim0,Fin.elim0⟩
  | _,.push p g => (forward p).bind fun old=>
    (Access.row 2 (gateCell g old.support)).bind fun v=>
      Access.pure ⟨Fin.cases (fun z=>(v z).1) old.support,Fin.cases (fun z=>(v z).2) old.overlap⟩

theorem forward_bound {n : ℕ} (p : Program (Gate B) n) : (forward p).touches≤4*Fintype.card B*n := by
  induction p with
  | empty => simp [forward,Access.pure]
  | push p g ih =>
    have h := Access.row_bound 2 2 (gateCell g (forward p).value.support) (fun b=>by cases g <;> first | exact Nat.zero_le 2 | exact le_rfl)
    change (forward p).touches+((Access.row 2 (gateCell g (forward p).value.support)).touches+0)≤_
    simp only [add_zero] at *
    nlinarith

def encodes {n : ℕ} (p : Program (Gate B) n) (F : PairBits B n) : Prop :=
  (∀i z,F.support i z=decide (z∈supports p i)) ∧ (∀i z,F.overlap i z=decide (z∈overlaps p i))

theorem forward_correct {n : ℕ} (p : Program (Gate B) n) : encodes p (forward p).value := by
  induction p with
  | empty => exact ⟨fun i=>i.elim0,fun i=>i.elim0⟩
  | push p g ih =>
    have hnew (b:B) : (gateCell g (forward p).value.support b).value=
        (decide (b∈g.support (supports p)),decide (b∈g.overlap (supports p))) := by
      cases g <;> simp [gateCell,binaryCell,Access.read,Access.pure,Access.bind,Gate.support,Gate.overlap,ih.1]
    constructor
    · intro i;refine Fin.cases (fun b=>congrArg Prod.fst (hnew b)) (fun i=>ih.1 i) i
    · intro i;refine Fin.cases (fun b=>congrArg Prod.snd (hnew b)) (fun i=>ih.2 i) i

#print axioms forward_correct
#print axioms forward_bound

end Paper7.FeaturePass
