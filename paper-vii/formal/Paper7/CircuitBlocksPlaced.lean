import Paper7.CircuitBlocksMixed

/-! Compile one block of an arbitrary original gate table. The source
register ordering is retained. A foreign gate is either read at its
named boundary or replaced by an unused zero record. -/

namespace Paper7.CircuitBlocks.Placed
open SharedCircuit TruthCNF

def liftGate (f : Fin k→Fin m) : Gate I k→Gate I m
  | .input i => .input i
  | .constant d => .constant d
  | .binary op i j => .binary op (f i) (f j)

def record : {k : ℕ} → Program (Gate I) k → Fin k→Gate I k
  | _,.empty,j => Fin.elim0 j
  | _,.push p g,j => Fin.cases (liftGate Fin.succ g) (fun i => liftGate Fin.succ (record p i)) j

theorem lift_value (f : Fin k→Fin m) (g : Gate I k) (x : I→Bool) (v : Fin m→Bool) :
    (liftGate f g).value x v=g.value x (v ∘ f) := by cases g <;> rfl

theorem record_eq (p : Program (Gate I) n) (x : I→Bool) (v : Fin n→Bool) (j : Fin n) :
    (record p j).value x v=QuadraticVerifier.Selected.expected p x v j := by
  induction p with
  | empty => exact Fin.elim0 j
  | push p g ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · exact lift_value Fin.succ g x v
    · exact (lift_value Fin.succ (record p i) x v).trans (ih (v ∘ Fin.succ) i)

theorem fixed_iff (p : Program (Gate I) n) (x : I→Bool) (v : Fin n→Bool) :
    (∀j,v j=(record p j).value x v) ↔ v=p.run (Gate.value x) := by
  simp only [record_eq,QuadraticVerifier.Selected.expected_unique]

structure Placement (I B : Type) (n : ℕ) where
  inputOwner : I→B
  gateOwner : Fin n→B
  exportInput : I→Bool
  exportGate : Fin n→Bool

namespace Placement
variable {I B : Type} [DecidableEq B] (P : Placement I B n)

abbrev Priv (b : B) := {i : I // P.exportInput i=false ∧ P.inputOwner i=b}
abbrev Port := {i : I // P.exportInput i=true}⊕{j : Fin n // P.exportGate j=true}

def ownGate (b : B) : Gate I k→Gate (P.Priv b ⊕ P.Port) k
  | .constant q => .constant q
  | .binary op i j => .binary op i j
  | .input i =>
    if h : P.exportInput i=true then .input (.inr (.inl ⟨i,h⟩))
    else if hb : P.inputOwner i=b then .input (.inl ⟨i,Bool.eq_false_iff.mpr h,hb⟩)
    else .constant false

def localGate (b : B) (j : Fin n) (g : Gate I k) : Gate (P.Priv b⊕P.Port) k :=
  if P.gateOwner j=b then P.ownGate b g
  else if h : P.exportGate j=true then .input (.inr (.inr ⟨j,h⟩)) else .constant false

def localTable (b : B) : {k : ℕ}→Program (Gate I) k→(Fin k→Fin n)→Program (Gate (P.Priv b⊕P.Port)) k
  | _,.empty,_ => .empty
  | _,.push p g,f => .push (localTable b p (f ∘ Fin.succ)) (P.localGate b (f 0) g)

theorem lift_local (b : B) (j : Fin n) (f : Fin k→Fin m) (g : Gate I k) :
    liftGate f (P.localGate b j g)=P.localGate b j (liftGate f g) := by
  by_cases h : P.gateOwner j=b
  · cases g with
    | input i =>
      by_cases hi : P.exportInput i=true <;> by_cases hb : P.inputOwner i=b <;>
        simp [localGate,h,ownGate,liftGate,hi,hb]
    | constant => simp [localGate,h,ownGate,liftGate]
    | binary => simp [localGate,h,ownGate,liftGate]
  · by_cases pub : P.exportGate j=true <;> simp [localGate,h,pub,liftGate]

theorem local_record (b : B) (p : Program (Gate I) k) (f : Fin k→Fin n) (j : Fin k) :
    record (P.localTable b p f) j=P.localGate b (f j) (record p j) := by
  induction p with
  | empty => exact Fin.elim0 j
  | push p g ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · exact P.lift_local b (f 0) Fin.succ g
    · change liftGate Fin.succ (record (P.localTable b p (f ∘ Fin.succ)) i)=_
      rw [ih,P.lift_local]
      rfl

def run (p : Program (Gate I) n) (b : B) (a : P.Port→Bool) (x : P.Priv b→Bool) :=
  (P.localTable b p id).run (Gate.value (Sum.elim x a))

theorem run_eq (p : Program (Gate I) n) (b : B) (a : P.Port→Bool) (x : P.Priv b→Bool) (j : Fin n) :
    P.run p b a x j=(P.localGate b j (record p j)).value (Sum.elim x a) (P.run p b a x) := by
  have H := (fixed_iff (P.localTable b p id) (Sum.elim x a) _).mpr rfl j
  rw [P.local_record] at H
  exact H

def Legal (p : Program (Gate I) n) : Prop := ∀ j,match record p j with
  | .constant _ => True
  | .input i => P.inputOwner i=P.gateOwner j ∨ P.exportInput i=true
  | .binary _ s t => (P.gateOwner s=P.gateOwner j ∨ P.exportGate s=true) ∧
    (P.gateOwner t=P.gateOwner j ∨ P.exportGate t=true)

end Placement
end Paper7.CircuitBlocks.Placed
#print axioms Paper7.CircuitBlocks.Placed.Placement.local_record
#print axioms Paper7.CircuitBlocks.Placed.Placement.run_eq
