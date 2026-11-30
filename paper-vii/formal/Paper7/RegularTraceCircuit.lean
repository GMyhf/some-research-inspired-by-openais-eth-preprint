import Paper7.RegularQuotientCircuit

/-! The truncated germ of a gatewise legal shared rational trace at the
origin, represented by an actual division-free circuit. -/

namespace Paper7.RegularTraceCircuit

open scoped BigOperators
open SharedCircuit TreeDescent HomogeneousCompilation PowerSeries RationalCircuit

variable {I : Type} {F : Type*} [Field F]

noncomputable def series : MvPolynomial I F →+* PowerSeries (MvPolynomial I F) :=
  Polynomial.coeToPowerSeries.ringHom.comp DegreeComponent.scale

theorem series_constant (P : MvPolynomial I F) :
    constantCoeff (series P)=MvPolynomial.C (MvPolynomial.eval (fun _ => 0) P) := by
  have hh : (constantCoeff (R:=MvPolynomial I F)).comp series =
      MvPolynomial.C.comp (MvPolynomial.eval (fun _ : I => (0:F))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [series,DegreeComponent.scale]
    · intro i
      simp [series,DegreeComponent.scale]
  exact DFunLike.congr_fun hh P

noncomputable def scalarUnit (a : F) (ha : a≠0) : (MvPolynomial I F)ˣ :=
  Units.map MvPolynomial.C.toMonoidHom (Units.mk0 a ha)

@[simp] theorem scalarUnit_value (a : F) (ha : a≠0) :
    (scalarUnit (I:=I) a ha : MvPolynomial I F)=MvPolynomial.C a := rfl

@[simp] theorem scalarUnit_inverse (a : F) (ha : a≠0) :
    (↑(scalarUnit (I:=I) a ha)⁻¹ : MvPolynomial I F)=MvPolynomial.C a⁻¹ := rfl

noncomputable def originDen (t : Trace I F) : F := MvPolynomial.eval (fun _ => 0) t.den

theorem originDen_ne_zero (t : Trace I F) (y : F) (hy : t.run (fun _ => 0)=some y) :
    originDen t≠0 := (t.run_polynomials (fun _ => 0) y hy).1

noncomputable def germ (t : Trace I F) (h : originDen t≠0) : PowerSeries (MvPolynomial I F) :=
  series t.num * invOfUnit (series t.den) (scalarUnit (originDen t) h)

/-- The germ is the exact quotient of the syntactically cleared polynomial
pair. This is a formal identity, not agreement on a finite field grid. -/
theorem germ_identity (t : Trace I F) (h : originDen t≠0) :
    series t.den*germ t h=series t.num := by
  have hu : constantCoeff (series t.den)=(scalarUnit (I:=I) (originDen t) h : MvPolynomial I F) :=
    series_constant t.den
  simp only [germ]
  rw [mul_left_comm,mul_invOfUnit _ _ hu,mul_one]

noncomputable def compile (d : ℕ) (t : Trace I F) : Circuit F I (Fin (d+1)) :=
  RegularQuotientCircuit.quotient d (RationalCircuit.compile t.program).body
    ((RationalCircuit.compile t.program).numerator t.output)
    ((RationalCircuit.compile t.program).denominator t.output) (originDen t)⁻¹

theorem compile_cost (d : ℕ) (t : Trace I F) :
    (compile d t).gates≤(8*t.length+5)*(d+1)^2 := by
  have hc := RegularQuotientCircuit.quotient_cost d (RationalCircuit.compile t.program).body
    ((RationalCircuit.compile t.program).numerator t.output)
    ((RationalCircuit.compile t.program).denominator t.output) (originDen t)⁻¹
  have hn := RationalCircuit.cleared_cost t.program
  unfold compile
  exact hc.trans (Nat.mul_le_mul_right _ (by omega))

theorem arithmetic_series {n : ℕ} (p : Program (ArithGate I F) n) (i : Fin n) :
    (((p.mapConstants (Polynomial.C.comp MvPolynomial.C)).values
      (fun j => Polynomial.C (MvPolynomial.X j)*Polynomial.X)) i : PowerSeries (MvPolynomial I F))=
        series (p.formal.values MvPolynomial.X i) := by
  rw [← ArithmeticCompilation.formal_eval₂]
  rfl

theorem compile_correct (d : ℕ) (t : Trace I F) (h : originDen t≠0) (k : Fin (d+1)) :
    (compile d t).evalMap MvPolynomial.C MvPolynomial.X k=coeff k.val (germ t h) := by
  have hc := RegularQuotientCircuit.quotient_correct
    (MvPolynomial.C : F →+* MvPolynomial I F) d (RationalCircuit.compile t.program).body
    ((RationalCircuit.compile t.program).numerator t.output)
    ((RationalCircuit.compile t.program).denominator t.output) (originDen t)⁻¹
    MvPolynomial.X (scalarUnit (originDen t) h) rfl k
  dsimp only at hc
  rw [arithmetic_series,arithmetic_series] at hc
  exact hc

/-- A successful actual execution at the origin supplies the only
regularity input. Every Taylor coefficient through d is then available on
the returned circuit, with the displayed total gate charge. -/
theorem regular_trace (d : ℕ) (t : Trace I F) (y : F)
    (hy : t.run (fun _ => 0)=some y) :
    ∃ C : Circuit F I (Fin (d+1)), C.gates≤(8*t.length+5)*(d+1)^2 ∧
      ∀ k : Fin (d+1), C.evalMap MvPolynomial.C MvPolynomial.X k=
        coeff k.val (germ t (originDen_ne_zero t y hy)) :=
  ⟨compile d t,compile_cost d t,compile_correct d t (originDen_ne_zero t y hy)⟩

#print axioms series_constant
#print axioms germ_identity
#print axioms compile_cost
#print axioms compile_correct
#print axioms regular_trace

end Paper7.RegularTraceCircuit
