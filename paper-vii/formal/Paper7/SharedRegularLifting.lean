import Paper7.SharedRegularPorts

namespace Paper7.SharedRegularLifting

open scoped BigOperators
open SharedCircuit TreeDescent HomogeneousCompilation RationalCircuit
open RegularPortLifting

variable {J : Type} [Fintype J] [DecidableEq J] {F : Type*} [Field F]

noncomputable def compile (d : ℕ) {T n : ℕ}
    (ports : Program (RationalCircuit.Gate (Input J) F) T) (out : Input J → Fin T)
    (p : Program (ArithGate (Input J) F) n) (o : Fin n) : Circuit F (Input J) Unit :=
  .seq (SharedRegularPorts.compile d ports out) (SeriesCompilation.extract d p o)

omit [DecidableEq J] in
theorem compile_cost (d : ℕ) {T n : ℕ}
    (ports : Program (RationalCircuit.Gate (Input J) F) T) (out : Input J → Fin T)
    (p : Program (ArithGate (Input J) F) n) (o : Fin n) :
    (compile d ports out p o).gates≤(8*T+2+3*Fintype.card (Input J)+2*n)*(d+1)^2 := by
  change (SharedRegularPorts.compile d ports out).gates+(SeriesCompilation.extract d p o).gates≤_
  have h1 := SharedRegularPorts.compile_cost d ports out
  have h2 := SeriesCompilation.extract_cost d p o
  nlinarith

theorem outputs_injective {T : ℕ}
    (ports : Program (RationalCircuit.Gate (Input J) F) T) (out : Input J → Fin T)
    (h : ∀ i, RegularTraceCircuit.originDen (SharedRegularPorts.trace ports (out i))≠0)
    (hcheck : ∀ i, RegularPortCertificate.check (SharedRegularPorts.trace ports (out i)) i) :
    Function.Injective out := by
  intro i j hij
  have hi := ((RegularPortCertificate.check_iff _ (h i) i).mp (hcheck i)).2
  have hj := ((RegularPortCertificate.check_iff _ (h j) j).mp (hcheck j)).2
  apply MvPolynomial.X_injective (R:=F)
  rw [← hi,← hj]
  congr 2
  exact congrArg (SharedRegularPorts.trace ports) hij

/-- A whole combined local port graph is cleared and truncated once.
Valid independent first-order ports must name distinct registers, which
absorbs the output-coordinate work into the combined source length T. -/
theorem exact_weighted_lifting (c : (J → Bool) → F) {T n : ℕ}
    (ports : Program (RationalCircuit.Gate (Input J) F) T) (out : Input J → Fin T)
    (v : Fin T → F) (hlegal : RationalCircuit.evaluate (fun _ => 0) ports=some v)
    (hcheck : ∀ i, RegularPortCertificate.check (SharedRegularPorts.trace ports (out i)) i)
    (p : Program (ArithGate (Input J) F) n) (o : Fin n)
    (hp : p.formal.values MvPolynomial.X o=weighted c) :
    ∃ Q : Circuit F (Input J) Unit,
      Q.gates≤(11*T+2+2*n)*(Fintype.card J+1)^2 ∧
        Q.evalMap MvPolynomial.C MvPolynomial.X ()=weighted c := by
  have hrun (i : Input J) :
      (SharedRegularPorts.trace ports (out i)).run (fun _ => 0)=some (v (out i)) := by
    simp [SharedRegularPorts.trace,Trace.run,hlegal]
  let h (i : Input J) := RegularTraceCircuit.originDen_ne_zero _ _ (hrun i)
  let port (i : Input J) := RegularTraceCircuit.germ (SharedRegularPorts.trace ports (out i)) (h i)
  have hcount : Fintype.card (Input J)≤T := by
    simpa using Fintype.card_le_of_injective out (outputs_injective ports out h hcheck)
  refine ⟨compile (Fintype.card J) ports out p o,?_,?_⟩
  · exact (compile_cost _ ports out p o).trans
      (Nat.mul_le_mul_right _ (by omega))
  · have he : (SharedRegularPorts.compile (Fintype.card J) ports out).evalMap
        MvPolynomial.C MvPolynomial.X=
          fun z => PowerSeries.coeff z.2.val (port z.1) := by
      funext z
      exact SharedRegularPorts.compile_correct _ ports out h z.1 z.2
    change (SeriesCompilation.extract (Fintype.card J) p o).evalMap MvPolynomial.C
      ((SharedRegularPorts.compile (Fintype.card J) ports out).evalMap
        MvPolynomial.C MvPolynomial.X) ()=_
    rw [he,SeriesCompilation.extract_correct
      (MvPolynomial.C : F →+* MvPolynomial (Input J) F) _ p o port,
      ← ArithmeticCompilation.formal_eval₂,hp,weighted_substitution]
    have hc (i : Input J) : PowerSeries.coeff 0 (port i)=0 ∧
        PowerSeries.coeff 1 (port i)=MvPolynomial.X i :=
      (RegularPortCertificate.check_iff _ (h i) i).mp (hcheck i)
    exact (RegularPortSeries.marked_initial (fun z => MvPolynomial.C (c z))
      (fun j b => port (j,b)) (fun j b => (hc (j,b)).1)
      (fun j b => MvPolynomial.X (j,b)) (fun j b => (hc (j,b)).2)).2

#print axioms compile_cost
#print axioms outputs_injective
#print axioms exact_weighted_lifting

end Paper7.SharedRegularLifting
