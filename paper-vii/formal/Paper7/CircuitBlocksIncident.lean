import Paper7.CircuitBlocksPhysical

/-! Individual entries depend only on the ports incident to their own
source table. Dependency is checked from original gate pointers.
Padding other port names with a fixed bit preserves each entry. -/

namespace Paper7.CircuitBlocks.Placed.Placement
open SharedCircuit TruthCNF
open scoped BigOperators
variable {I B : Type} [DecidableEq B] (P : Placement I B n)

def Touches (p : Program (Gate I) n) (b : B) : P.Port→Prop
  | .inl i => P.inputOwner i.val=b ∨ ∃k,P.gateOwner k=b ∧ record p k=.input i.val
  | .inr j => P.gateOwner j.val=b ∨ ∃k op u v,P.gateOwner k=b ∧ record p k=.binary op u v ∧ (u=j.val ∨ v=j.val)

def update (b : B) (a : P.Port→Bool) (v : Fin n→Bool) (j : Fin n) :=
  if P.gateOwner j=b then v j else if h : P.exportGate j=true then a (.inr ⟨j,h⟩) else false

theorem used_value (p : Program (Gate I) n) (b : B) (a a' : P.Port→Bool) (x : P.Priv b→Bool)
    (agrees : ∀s,P.Touches p b s→a s=a' s) (j : Fin n)
    (seen : ∀h:P.exportGate j=true,P.Touches p b (.inr ⟨j,h⟩)) :
    P.update b a' (P.run p b a x) j=P.run p b a x j := by
  by_cases own : P.gateOwner j=b
  · simp [update,own]
  · by_cases pub : P.exportGate j=true
    · exact (show P.update b a' (P.run p b a x) j=a' (.inr ⟨j,pub⟩) by simp [update,own,pub]).trans
        ((agrees _ (seen pub)).symm.trans (P.foreign p b a x j own pub).symm)
    · rw [P.run_eq p b a x j]
      simp [localGate,update,own,pub,Gate.value]

theorem updated_run (p : Program (Gate I) n) (b : B) (a a' : P.Port→Bool) (x : P.Priv b→Bool)
    (agrees : ∀s,P.Touches p b s→a s=a' s) :
    P.run p b a' x=P.update b a' (P.run p b a x) := by
  symm
  apply (fixed_iff (P.localTable b p id) _ _).mp
  intro j
  rw [P.local_record]
  change P.update b a' (P.run p b a x) j=(P.localGate b j (record p j)).value (Sum.elim x a') _
  by_cases own : P.gateOwner j=b
  · rw [update,if_pos own,P.run_eq p b a x j]
    simp only [localGate,own,if_true]
    cases eq : record p j with
    | constant q => rfl
    | input i =>
      by_cases pub : P.exportInput i=true
      · exact (show _ from by
          simpa [ownGate,pub,Gate.value] using agrees (.inl ⟨i,pub⟩) (Or.inr ⟨j,own,eq⟩))
      · by_cases here : P.inputOwner i=b <;> simp [ownGate,pub,here,Gate.value]
    | binary op u v =>
      change op (P.run p b a x u) (P.run p b a x v)=op _ _
      exact congrArg₂ op
        (P.used_value p b a a' x agrees u (fun _ => Or.inr ⟨j,op,u,v,own,eq,Or.inl rfl⟩)).symm
        (P.used_value p b a a' x agrees v (fun _ => Or.inr ⟨j,op,u,v,own,eq,Or.inr rfl⟩)).symm
  · by_cases pub : P.exportGate j=true <;> simp [update,localGate,own,pub,Gate.value]

theorem patch_congr (p : Program (Gate I) n) (out : Fin n) (b : B) (a a' : P.Port→Bool)
    (x : P.Priv b→Bool) (agrees : ∀s,P.Touches p b s→a s=a' s) :
    P.Patch p out a b x ↔ P.Patch p out a' b x := by
  have owner (j : Fin n) (h : P.gateOwner j=b) : P.run p b a' x j=P.run p b a x j := by
    rw [P.updated_run p b a a' x agrees]
    simp [update,h]
  constructor
  · rintro ⟨port,output⟩
    exact ⟨fun j own pub => (owner j own).trans ((port j own pub).trans (agrees (.inr ⟨j,pub⟩) (Or.inl own))),
      fun own => (owner out own).trans (output own)⟩
  · rintro ⟨port,output⟩
    exact ⟨fun j own pub => (owner j own).symm.trans ((port j own pub).trans (agrees (.inr ⟨j,pub⟩) (Or.inl own)).symm),
      fun own => (owner out own).symm.trans (output own)⟩

noncomputable def pad (p : Program (Gate I) n) (b : B) (a : {s:P.Port // P.Touches p b s}→Bool) :
    P.Port→Bool := by classical exact fun s => if h:P.Touches p b s then a ⟨s,h⟩ else false

theorem incident_entry (p : Program (Gate I) n) (out : Fin n) (b : B) (a : P.Port→Bool) :
    P.entry p out (P.pad p b (fun s => a s.val)) b=P.entry p out a b := by
  classical
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  apply P.patch_congr
  intro s h
  simp [pad,h]

end Paper7.CircuitBlocks.Placed.Placement
#print axioms Paper7.CircuitBlocks.Placed.Placement.incident_entry
