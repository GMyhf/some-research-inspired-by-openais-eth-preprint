import Paper7.CircuitBlocksPlaced

/-! The equality pins glue actual local gate executions to the unique
trace of the source DAG. Private and exported original inputs are
recovered verbatim from the boundary and owner data. -/

namespace Paper7.CircuitBlocks.Placed.Placement
open SharedCircuit TruthCNF
variable {I B : Type} [DecidableEq B] (P : Placement I B n)

abbrev Choices := (b : B)→P.Priv b→Bool

def inputs (a : P.Port→Bool) (x : P.Choices) (i : I) : Bool :=
  if h : P.exportInput i=true then a (.inl ⟨i,h⟩) else x (P.inputOwner i) ⟨i,Bool.eq_false_iff.mpr h,rfl⟩

def actual (p : Program (Gate I) n) (a : P.Port→Bool) (x : P.Choices) (j : Fin n) :=
  P.run p (P.gateOwner j) a (x _) j

def Patch (p : Program (Gate I) n) (out : Fin n) (a : P.Port→Bool) (b : B) (x : P.Priv b→Bool) :=
  (∀j,P.gateOwner j=b→∀h:P.exportGate j=true,P.run p b a x j=a (.inr ⟨j,h⟩)) ∧
  (P.gateOwner out=b→P.run p b a x out=true)

def Fit (b : B) (g : Gate I n) (localv global : Fin n→Bool) := match g with
  | .constant _ => True
  | .input i => P.inputOwner i=b ∨ P.exportInput i=true
  | .binary _ s t => localv s=global s ∧ localv t=global t

theorem own_value (b : B) (g : Gate I n) (a : P.Port→Bool) (x : P.Choices)
    (l v : Fin n→Bool) (fit : P.Fit b g l v) :
    (P.ownGate b g).value (Sum.elim (x b) a) l=g.value (P.inputs a x) v := by
  cases g with
  | input i =>
    change P.inputOwner i=b ∨ P.exportInput i=true at fit
    by_cases pub : P.exportInput i=true
    · simp [ownGate,inputs,Gate.value,pub]
    · have hb := fit.resolve_right pub
      subst b
      simp [ownGate,inputs,Gate.value,pub]
  | constant => rfl
  | binary op s t =>
    change l s=v s ∧ l t=v t at fit
    exact congrArg₂ op fit.1 fit.2

theorem foreign (p : Program (Gate I) n) (b : B) (a : P.Port→Bool) (x : P.Priv b→Bool)
    (j : Fin n) (away : P.gateOwner j≠b) (pub : P.exportGate j=true) :
    P.run p b a x j=a (.inr ⟨j,pub⟩) := by
  rw [P.run_eq p b a x j]
  simp [localGate,away,pub,Gate.value]

theorem glued (p : Program (Gate I) n) (out : Fin n) (legal : P.Legal p) (a : P.Port→Bool)
    (x : P.Choices) (ok : ∀b,P.Patch p out a b (x b)) :
    P.actual p a x=p.run (Gate.value (P.inputs a x)) ∧
    p.run (Gate.value (P.inputs a x)) out=true := by
  have link (b : B) (j : Fin n) (condition : P.gateOwner j=b ∨ P.exportGate j=true) :
      P.run p b a (x b) j=P.actual p a x j := by
    by_cases own : P.gateOwner j=b
    · subst b; rfl
    · have pub := condition.resolve_left own
      exact (P.foreign p b a (x b) j own pub).trans ((ok (P.gateOwner j)).1 j rfl pub).symm
  have trace : P.actual p a x=p.run (Gate.value (P.inputs a x)) := by
    apply (fixed_iff p _ _).mp
    intro j
    change P.run p (P.gateOwner j) a (x _) j=_
    rw [P.run_eq p (P.gateOwner j) a (x _) j]
    simp only [localGate]
    apply P.own_value
    have h := legal j
    cases hr : record p j with
    | constant => trivial
    | input => simpa only [hr] using h
    | binary op s t =>
      simp only [hr] at h
      exact ⟨link _ s h.1,link _ t h.2⟩
  exact ⟨trace,(congrFun trace out).symm.trans ((ok (P.gateOwner out)).2 rfl)⟩

def canonical (p : Program (Gate I) n) (x : I→Bool) : P.Port→Bool :=
  Sum.elim (fun i => x i.val) (fun j => p.run (Gate.value x) j.val)

def restrict (x : I→Bool) : P.Choices := fun _ i => x i.val

omit [DecidableEq B] in
theorem inputs_canonical (p : Program (Gate I) n) (x : I→Bool) :
    P.inputs (P.canonical p x) (P.restrict x)=x := by
  funext i
  by_cases h : P.exportInput i=true <;> simp [inputs,h,canonical,restrict]

def view (b : B) (v : Fin n→Bool) (j : Fin n) : Bool :=
  if P.gateOwner j=b ∨ P.exportGate j=true then v j else false

theorem canonical_run (p : Program (Gate I) n) (legal : P.Legal p) (x : I→Bool) (b : B) :
    P.run p b (P.canonical p x) (P.restrict x b)=P.view b (p.run (Gate.value x)) := by
  symm
  apply (fixed_iff (P.localTable b p id) _ _).mp
  intro j
  rw [P.local_record]
  change P.view b (p.run (Gate.value x)) j=
    (P.localGate b j (record p j)).value (Sum.elim (P.restrict x b) (P.canonical p x)) _
  by_cases own : P.gateOwner j=b
  · rw [localGate,if_pos own]
    have H := P.own_value b (record p j) (P.canonical p x) (P.restrict x)
      (P.view b (p.run (Gate.value x))) (p.run (Gate.value x))
    rw [P.inputs_canonical] at H
    have fit : P.Fit b (record p j) (P.view b (p.run (Gate.value x))) (p.run (Gate.value x)) := by
      have h := legal j
      cases hr : record p j with
      | constant => trivial
      | input => simpa only [hr,own] using h
      | binary op s t =>
        simp only [hr,own] at h
        exact ⟨if_pos h.1,if_pos h.2⟩
    rw [H fit]
    simpa only [view,own,true_or,if_true] using (fixed_iff p x _).mpr rfl j
  · by_cases pub : P.exportGate j=true <;> simp [view,localGate,own,pub,Gate.value,canonical]

theorem canonical_patch (p : Program (Gate I) n) (out : Fin n) (legal : P.Legal p) (x : I→Bool)
    (hit : p.run (Gate.value x) out=true) (b : B) :
    P.Patch p out (P.canonical p x) b (P.restrict x b) := by
  constructor
  · intro j own pub
    rw [P.canonical_run p legal]
    simp [view,own,canonical]
  · intro own
    rw [P.canonical_run p legal]
    simpa [view,own] using hit

end Paper7.CircuitBlocks.Placed.Placement
#print axioms Paper7.CircuitBlocks.Placed.Placement.glued
#print axioms Paper7.CircuitBlocks.Placed.Placement.canonical_patch
