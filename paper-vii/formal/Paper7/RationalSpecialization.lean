import Paper7.DivisionElimination

/-! Wirewise specialization of actual partial rational traces. The theorem
preserves their partial semantics, not merely their final rational function.
The hybrid lower-bound consequence names the exact target circuit model. -/

namespace Paper7.RationalSpecialization

open SharedCircuit RationalCircuit MvPolynomial

variable {I J : Type} {F : Type*} [Field F]

def specializeGate (s : I → J ⊕ F) {n : ℕ} : Gate I F n → Gate J F n
  | .input i => (s i).elim Gate.input Gate.constant
  | .constant c => .constant c
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j
  | .div i j => .div i j

def specializeProgram (s : I → J ⊕ F) :
    {n : ℕ} → Program (Gate I F) n → Program (Gate J F) n
  | _, .empty => .empty
  | _, .push p g => .push (specializeProgram s p) (specializeGate s g)

def substitute (s : I → J ⊕ F) (x : J → F) : I → F := fun i => (s i).elim x id

theorem specializeGate_value (s : I → J ⊕ F) (x : J → F) {n : ℕ}
    (g : Gate I F n) (old : Fin n → F) :
    (specializeGate s g).value x old=g.value (substitute s x) old := by
  cases g with
  | input i => cases h : s i <;> simp [specializeGate,Gate.value,substitute,h]
  | constant c => rfl
  | add i j => rfl
  | sub i j => rfl
  | mul i j => rfl
  | div i j => rfl

theorem specializeProgram_value (s : I → J ⊕ F) (x : J → F) {n : ℕ}
    (p : Program (Gate I F) n) :
    evaluate x (specializeProgram s p)=evaluate (substitute s x) p := by
  induction p with
  | empty => rfl
  | push p g ih => simp only [specializeProgram,evaluate,ih,specializeGate_value]

def specializeTrace (s : I → J ⊕ F) (t : Trace I F) : Trace J F where
  length := t.length
  program := specializeProgram s t.program
  output := t.output

theorem specializeTrace_value (s : I → J ⊕ F) (t : Trace I F) (x : J → F) :
    (specializeTrace s t).run x=t.run (substitute s x) := by
  simp only [specializeTrace,Trace.run,specializeProgram_value]

def scaleTrace (a : F) (t : Trace I F) : Trace I F where
  length := t.length+2
  program := .push (.push t.program (.constant a)) (.mul 0 t.output.succ)
  output := 0

theorem scaleTrace_value (a : F) (t : Trace I F) (x : I → F) :
    (scaleTrace a t).run x=(t.run x).map (fun y => a*y) := by
  cases ht : evaluate x t.program with
  | none => simp [scaleTrace,Trace.run,evaluate,ht]
  | some old => simp [scaleTrace,Trace.run,evaluate,ht,Gate.value]

def ComponentLowerBound (H : MvPolynomial I F) (d L : ℕ) : Prop :=
  ∀ Q : DivisionElimination.Output I F,
    homogeneousComponent d (Q.body.formal.values X Q.port)=H → L≤Q.length

/-- The domain, cover, all successful divisions, and every acquisition are
part of the supplied executed traces. A length bound is applied only after
the genuinely realized trace has been obtained. -/
theorem hybrid_cost {T : Type*} [Fintype T]
    (D : Set (I → F)) (hD : TraceTransfer.Determining D)
    (allowed : T → Set (I → F)) (traces : T → Trace I F)
    (H : MvPolynomial I F) (d L C : ℕ) (hH : H.IsHomogeneous d)
    (lower : ComponentLowerBound H d L)
    (cover : ∀ x∈D, ∃ t, x∈allowed t)
    (correct : ∀ t x, x∈D → x∈allowed t → (traces t).run x=some (eval x H))
    (cost : ∀ t, (∃ x∈D, x∈allowed t) → (traces t).length≤C) :
    L≤12*C+10+5*(d+1).size := by
  obtain ⟨t,ht,Q,hQ,hpoly⟩ :=
    DivisionElimination.determining_component D hD allowed traces H d hH cover correct
  exact (lower Q hpoly).trans (hQ.trans (by have := cost t ht; omega))

theorem specialized_hybrid_cost {T : Type*} [Fintype T]
    (s : I → J ⊕ F) (a : F) (D : Set (J → F)) (hD : TraceTransfer.Determining D)
    (allowed : T → Set (J → F)) (traces : T → Trace I F)
    (H : MvPolynomial J F) (d L C : ℕ) (hH : H.IsHomogeneous d)
    (lower : ComponentLowerBound H d L)
    (cover : ∀ x∈D, ∃ t, x∈allowed t)
    (correct : ∀ t x, x∈D → x∈allowed t →
      ∃ y, (traces t).run (substitute s x)=some y ∧ a*y=eval x H)
    (cost : ∀ t, (∃ x∈D, x∈allowed t) → (traces t).length≤C) :
    L≤12*(C+2)+10+5*(d+1).size := by
  apply hybrid_cost D hD allowed (fun t => scaleTrace a (specializeTrace s (traces t)))
    H d L (C+2) hH lower cover
  · intro t x hx hat
    obtain ⟨y,hy,he⟩ := correct t x hx hat
    rw [scaleTrace_value,specializeTrace_value,hy]
    simpa using he
  · intro t ht
    exact Nat.add_le_add_right (cost t ht) 2

def cancelledTrace : Trace Bool F where
  length := 4
  program := .push (.push (.push (.push .empty (.input false)) (.input true))
    (.mul 1 0)) (.div 0 1)
  output := 0

theorem cancelledTrace_value (x y : F) (hy : y≠0) :
    (cancelledTrace (F := F)).run (fun b => if b then y else x)=some x := by
  classical
  simp [cancelledTrace,Trace.run,evaluate,Gate.value]
  change y≠0 ∧ x*y/y=x
  exact ⟨hy,by simp [hy]⟩

theorem cancelledTrace_invalid (x : F) :
    (cancelledTrace (F := F)).run (fun b => if b then 0 else x)=none := by
  simp [cancelledTrace,Trace.run,evaluate,Gate.value]
  rfl

#print axioms specializeProgram_value
#print axioms scaleTrace_value
#print axioms hybrid_cost
#print axioms specialized_hybrid_cost
#print axioms cancelledTrace_value
#print axioms cancelledTrace_invalid

end Paper7.RationalSpecialization
