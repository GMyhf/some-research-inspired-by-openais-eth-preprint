import Paper7.SharedRegularLifting

/-! A single combined port graph is tested at each basis direction once.
The verification cost is linear in its register count and in the number of
input directions, even before a proposed certificate is accepted. -/

namespace Paper7.SharedPortCheck

open scoped BigOperators
open SharedCircuit TreeDescent HomogeneousCompilation RationalCircuit

variable {I : Type} {F : Type*} [Field F]

noncomputable def compile (d : ℕ) {T : ℕ} (p : Program (RationalCircuit.Gate I F) T) :
    Circuit F I (Fin T × Fin (d+1)) := SharedRegularPorts.compile d p id

theorem compile_cost (d : ℕ) {T : ℕ} (p : Program (RationalCircuit.Gate I F) T) :
    (compile d p).gates≤(11*T+2)*(d+1)^2 := by
  have hh := SharedRegularPorts.compile_cost d p (id : Fin T → Fin T)
  simpa only [Fintype.card_fin,show 8*T+2+3*T=11*T+2 by omega] using hh

theorem point_correct {T : ℕ} (p : Program (RationalCircuit.Gate I F) T)
    (v : Fin T → F) (hv : RationalCircuit.evaluate (fun _ => 0) p=some v)
    (i : Fin T) (x : I → F) (k : Fin 2) :
    (compile 1 p).evalMap (RingHom.id F) x (i,k)=
      RegularPortCertificate.testValues (SharedRegularPorts.trace p i) x k := by
  have hrun (j : Fin T) : (SharedRegularPorts.trace p j).run (fun _ => 0)=some (v j) := by
    simp [SharedRegularPorts.trace,Trace.run,hv]
  let h (j : Fin T) := RegularTraceCircuit.originDen_ne_zero _ _ (hrun j)
  rw [RegularPortCertificate.eval_formal]
  unfold compile
  rw [SharedRegularPorts.compile_correct 1 p id h i k]
  rw [RegularPortCertificate.testValues,RegularPortCertificate.eval_formal,
    RegularTraceCircuit.compile_correct 1 _ (h i)]
  rfl

variable [Fintype I] [DecidableEq I]

noncomputable def check {T : ℕ} (p : Program (RationalCircuit.Gate I F) T)
    (out : I → Fin T) : Prop :=
  ∀ i, (compile 1 p).evalMap (RingHom.id F) (fun _ => 0) (out i,0)=0 ∧
    ∀ j, (compile 1 p).evalMap (RingHom.id F) (RegularFirstOrder.basisPoint j) (out i,1)=
      if i=j then 1 else 0

omit [Fintype I] in
theorem check_iff {T : ℕ} (p : Program (RationalCircuit.Gate I F) T)
    (v : Fin T → F) (hv : RationalCircuit.evaluate (fun _ => 0) p=some v)
    (out : I → Fin T) : check p out ↔
      ∀ i, RegularPortCertificate.check (SharedRegularPorts.trace p (out i)) i := by
  simp only [check,point_correct p v hv,RegularPortCertificate.check]

omit [DecidableEq I] in
theorem arithmetic_test_cost {T : ℕ} (p : Program (RationalCircuit.Gate I F) T) :
    (Fintype.card I+1)*(compile 1 p).gates≤(Fintype.card I+1)*(44*T+8) := by
  apply Nat.mul_le_mul_left
  have h := compile_cost 1 p
  nlinarith

#print axioms compile_cost
#print axioms point_correct
#print axioms check_iff
#print axioms arithmetic_test_cost

end Paper7.SharedPortCheck
