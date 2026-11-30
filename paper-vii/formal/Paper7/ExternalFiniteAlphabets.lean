import Paper7.AlgebraSignalNetwork

/-! Finite physical inputs and signals can have labels in any universe.
Transport every label by its finite enumeration while preserving every gate,
shared signal, actual output and cardinality in the original network. -/

noncomputable section

namespace Paper7.ExternalPrice.FiniteAlphabets

open SignalPrice MaskRank
open scoped BigOperators

universe u v

def axis (A : Type*) [Fintype A] : Axis := ⟨Fin (Fintype.card A), inferInstance⟩

variable {S : Type} {n : ℕ}
    (X : S → Type u) [∀ s, Fintype (X s)]
    (A : Fin n → Type v) [∀ i, Fintype (A i)]

def inputs : ((s : S) → X s) ≃ Labels (fun s => axis (X s)) :=
  Equiv.piCongrRight fun s => Fintype.equivFin (X s)

private theorem decode_input (x : (s : S) → X s) (s : S) :
    (Fintype.equivFin (X s)).symm ((inputs X x) s) = x s :=
  (Fintype.equivFin (X s)).symm_apply_apply (x s)

variable (owner : Fin n → S) (sites : Fin n → Finset S)
    (origin : ∀ i, owner i ∈ sites i)
    (gate : (i : Fin n) → X (owner i) →
      ((j : Fin n) → j < i → owner i ∈ sites j → A j) → A i)
    (out : (s : S) → X s → ((i : Fin n) → s ∈ sites i → A i) → F₂)

def network : Network (fun s => axis (X s)) n where
  signal i := axis (A i)
  owner := owner
  sites := sites
  origin := origin
  gate i z prev := Fintype.equivFin (A i)
    (gate i ((Fintype.equivFin (X (owner i))).symm z)
      (fun j hj used => (Fintype.equivFin (A j)).symm (prev j hj used)))
  output s z val := out s ((Fintype.equivFin (X s)).symm z)
    (fun i used => (Fintype.equivFin (A i)).symm (val i used))

def actual (x : (s : S) → X s) (i : Fin n) : A i :=
  (Fintype.equivFin (A i)).symm
    ((network X A owner sites origin gate out).execution (inputs X x) i)

/-- Decoding the original execution gives the supplied gate operation
on the physical input and the original shared predecessor values. -/
theorem actual_gate (x : (s : S) → X s) (i : Fin n) :
    actual X A owner sites origin gate out x i =
      gate i (x (owner i)) (fun j _ _ => actual X A owner sites origin gate out x j) := by
  unfold actual
  conv_lhs => rw [Network.execution.eq_1]
  simp only [network, Equiv.symm_apply_apply, decode_input]

theorem actual_unique (x : (s : S) → X s) (y : (i : Fin n) → A i)
    (consistent : ∀ i, y i = gate i (x (owner i)) (fun j _ _ => y j)) :
    y = actual X A owner sites origin gate out x := by
  funext i
  induction i using (measure (fun a : Fin n => a.val)).wf.induction with
  | h i ih =>
    rw [consistent i, actual_gate X A owner sites origin gate out x i]
    congr 1
    funext j hj _
    exact ih j hj

/-- Evaluate the original finite signal alphabets directly in chronological order. -/
def runSignal (x : (s : S) → X s) (i : Fin n) : A i :=
  gate i (x (owner i)) (fun j _hj _ => runSignal x j)
termination_by i.val
decreasing_by exact _hj

theorem actual_eq_runSignal (x : (s : S) → X s) :
    actual X A owner sites origin gate out x = runSignal X A owner sites gate x :=
  (actual_unique X A owner sites origin gate out x _ (fun i => runSignal.eq_1 X A owner sites gate x i)).symm

/-- Read one produced signal at its own site; all other local outputs are one. -/
def signalOutput (i : Fin n) (observe : A i → F₂) (s : S) (_ : X s)
    (available : (j : Fin n) → s ∈ sites j → A j) : F₂ := by
  classical
  exact if own : s = owner i then observe (available i (own.symm ▸ origin i)) else 1

def table [Fintype S] (x : (s : S) → X s) : F₂ :=
  ∏ s, out s (x s) (fun i _ => actual X A owner sites origin gate out x i)

theorem signal_table [Fintype S] (i : Fin n) (observe : A i → F₂) :
    table X A owner sites origin gate (signalOutput X A owner sites origin i observe) =
      fun x => observe (runSignal X A owner sites gate x i) := by
  classical
  funext x
  unfold table
  rw [Finset.prod_eq_single (owner i)]
  · simp [signalOutput, actual_eq_runSignal]
  · intro s _ different
    simp only [signalOutput, dif_neg different]
  · simp

theorem original_table [Fintype S] :
    (network X A owner sites origin gate out).result =
      (table X A owner sites origin gate out) ∘ (inputs X).symm := by
  funext z
  obtain ⟨x,rfl⟩ := (inputs X).surjective z
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  simp only [Network.result, table, actual, network, decode_input]

theorem signal_card (i : Fin n) :
    Fintype.card ((network X A owner sites origin gate out).signal i).ix = Fintype.card (A i) :=
  Fintype.card_fin _

#print axioms actual_gate
#print axioms actual_unique
#print axioms actual_eq_runSignal
#print axioms signal_table
#print axioms original_table
#print axioms signal_card

end Paper7.ExternalPrice.FiniteAlphabets
