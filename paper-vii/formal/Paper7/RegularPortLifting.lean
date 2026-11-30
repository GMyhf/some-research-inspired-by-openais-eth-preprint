import Paper7.RegularPortCertificate
import Paper7.SeriesCompilation
import Paper7.CircuitFamily

/-! Complete regular-port lifting: actual local rational traces are checked,
their truncated coefficients are compiled once, and a shared arithmetic
postprocessor is truncated on those real coefficient arrays. -/

namespace Paper7.RegularPortLifting

open scoped BigOperators
open SharedCircuit TreeDescent HomogeneousCompilation RationalCircuit

variable {J : Type} [Fintype J] [DecidableEq J] {F : Type*} [Field F]

abbrev Input (J : Type) := J × Bool

noncomputable def weighted (c : (J → Bool) → F) : MvPolynomial (Input J) F :=
  ∑ z, MvPolynomial.C (c z)*∏ j, MvPolynomial.X (j,z j)

noncomputable def compile (d : ℕ) (ports : Input J → Trace (Input J) F)
    {n : ℕ} (p : Program (ArithGate (Input J) F) n) (o : Fin n) : Circuit F (Input J) Unit :=
  .seq (CircuitFamily.parallel fun i => RegularTraceCircuit.compile d (ports i))
    (SeriesCompilation.extract d p o)

omit [DecidableEq J] in
theorem compile_cost (d : ℕ) (ports : Input J → Trace (Input J) F)
    {n : ℕ} (p : Program (ArithGate (Input J) F) n) (o : Fin n) :
    (compile d ports p o).gates≤
      ((∑ i, (8*(ports i).length+5))+2*n)*(d+1)^2 := by
  simp only [compile,Circuit.gates,CircuitFamily.parallel_cost]
  calc
    _≤(∑ i, (8*(ports i).length+5)*(d+1)^2)+2*n*(d+1)^2 :=
      Nat.add_le_add (Finset.sum_le_sum fun i _ => RegularTraceCircuit.compile_cost d (ports i))
        (SeriesCompilation.extract_cost d p o)
    _=_ := by rw [← Finset.sum_mul,add_mul]

omit [DecidableEq J] in
theorem compile_series (d : ℕ) (ports : Input J → Trace (Input J) F)
    (h : ∀ i, RegularTraceCircuit.originDen (ports i)≠0)
    {n : ℕ} (p : Program (ArithGate (Input J) F) n) (o : Fin n) :
    (compile d ports p o).evalMap MvPolynomial.C MvPolynomial.X ()=
      PowerSeries.coeff d
        ((p.mapConstants (PowerSeries.C.comp MvPolynomial.C)).values
          (fun i => RegularTraceCircuit.germ (ports i) (h i)) o) := by
  have he : (CircuitFamily.parallel fun i => RegularTraceCircuit.compile d (ports i)).evalMap
      MvPolynomial.C MvPolynomial.X=
        fun z : Input J × Fin (d+1) =>
          PowerSeries.coeff z.2.val (RegularTraceCircuit.germ (ports z.1) (h z.1)) := by
    funext z
    rw [CircuitFamily.parallel_correct,RegularTraceCircuit.compile_correct d (ports z.1) (h z.1)]
  change (SeriesCompilation.extract d p o).evalMap MvPolynomial.C
    ((CircuitFamily.parallel fun i => RegularTraceCircuit.compile d (ports i)).evalMap
      MvPolynomial.C MvPolynomial.X) ()=_
  rw [he]
  exact SeriesCompilation.extract_correct (MvPolynomial.C : F →+* MvPolynomial (Input J) F) d p o
    (fun i => RegularTraceCircuit.germ (ports i) (h i))

theorem weighted_substitution (c : (J → Bool) → F)
    (port : Input J → PowerSeries (MvPolynomial (Input J) F)) :
    MvPolynomial.eval₂Hom (PowerSeries.C.comp MvPolynomial.C) port (weighted c)=
      RegularPortSeries.marked (fun z => MvPolynomial.C (c z)) (fun j b => port (j,b)) := by
  simp only [weighted,map_sum,map_mul,map_prod,MvPolynomial.eval₂Hom_C,
    RingHom.comp_apply,MvPolynomial.eval₂Hom_X',RegularPortSeries.marked]

/-- All original port circuits and the postprocessing graph are charged.
The premise on p is the original independent literal-weight identity;
the first-order port checks justify replacing its inputs by rational ports. -/
theorem exact_weighted_lifting (c : (J → Bool) → F)
    (ports : Input J → Trace (Input J) F)
    (origin : Input J → F) (hlegal : ∀ i, (ports i).run (fun _ => 0)=some (origin i))
    (hcheck : ∀ i, RegularPortCertificate.check (ports i) i)
    {n : ℕ} (p : Program (ArithGate (Input J) F) n) (o : Fin n)
    (hp : p.formal.values MvPolynomial.X o=weighted c) :
    ∃ Q : Circuit F (Input J) Unit,
      Q.gates≤((∑ i, (8*(ports i).length+5))+2*n)*(Fintype.card J+1)^2 ∧
        Q.evalMap MvPolynomial.C MvPolynomial.X ()=weighted c := by
  let h (i : Input J) := RegularTraceCircuit.originDen_ne_zero (ports i) (origin i) (hlegal i)
  let port (i : Input J) := RegularTraceCircuit.germ (ports i) (h i)
  have hc (i : Input J) : PowerSeries.coeff 0 (port i)=0 ∧
      PowerSeries.coeff 1 (port i)=MvPolynomial.X i :=
    (RegularPortCertificate.check_iff (ports i) (h i) i).mp (hcheck i)
  refine ⟨compile (Fintype.card J) ports p o,compile_cost _ ports p o,?_⟩
  rw [compile_series _ ports h,← ArithmeticCompilation.formal_eval₂,hp,
    weighted_substitution]
  exact (RegularPortSeries.marked_initial (fun z => MvPolynomial.C (c z))
    (fun j b => port (j,b)) (fun j b => (hc (j,b)).1)
    (fun j b => MvPolynomial.X (j,b)) (fun j b => (hc (j,b)).2)).2

#print axioms compile_cost
#print axioms compile_series
#print axioms weighted_substitution
#print axioms exact_weighted_lifting

end Paper7.RegularPortLifting
