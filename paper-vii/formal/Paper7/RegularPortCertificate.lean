import Paper7.RegularFirstOrder

namespace Paper7.RegularPortCertificate

open scoped BigOperators
open TreeDescent HomogeneousCompilation RegularTraceCircuit RegularFirstOrder RationalCircuit

variable {R S T : Type*} {I O : Type} [CommRing R] [CommRing S] [CommRing T]

theorem map_evaluation (f : R →+* S) (g : S →+* T) (C : Circuit R I O)
    (x : I → S) (o : O) :
    C.evalMap (g.comp f) (g ∘ x) o=g (C.evalMap f x o) := by
  induction C with
  | wiring w => cases h : w o <;> simp [Circuit.evalMap,Wire.evalMap,h,Function.comp_def]
  | gate op a b =>
      cases op <;> cases a <;> cases b <;>
        simp [Circuit.evalMap,Wire.evalMap,Op.eval,Function.comp_def]
  | seq p q hp hq =>
      change q.evalMap (g.comp f) (p.evalMap (g.comp f) (g ∘ x)) o=_
      have he : p.evalMap (g.comp f) (g ∘ x)=g ∘ p.evalMap f x := funext (hp x)
      rw [he,hq]
      rfl
  | par p q hp hq => cases o with
      | inl i => exact hp x i
      | inr i => exact hq x i
  | bundle ps ih => exact ih o x ()

theorem eval_formal (C : Circuit R I O) (x : I → R) (o : O) :
    C.evalMap (RingHom.id R) x o=
      MvPolynomial.eval x (C.evalMap MvPolynomial.C MvPolynomial.X o) := by
  have hh := map_evaluation (MvPolynomial.C : R →+* MvPolynomial I R)
    (MvPolynomial.eval x) C MvPolynomial.X o
  have hc : (MvPolynomial.eval x).comp MvPolynomial.C=RingHom.id R := by
    ext a; simp
  have hx : MvPolynomial.eval x ∘ MvPolynomial.X=x := by funext i; simp
  rwa [hc,hx] at hh

variable {F : Type*} [Field F]

noncomputable def testValues (t : Trace I F) (x : I → F) : Fin 2 → F :=
  (RegularTraceCircuit.compile 1 t).evalMap (RingHom.id F) x

theorem test_zero (t : Trace I F) (h : originDen t≠0) :
    testValues t (fun _ => 0) 0=MvPolynomial.eval (fun _ => 0) t.num*(originDen t)⁻¹ := by
  rw [testValues,eval_formal,RegularTraceCircuit.compile_correct 1 t h]
  change MvPolynomial.eval (fun _ => 0) (PowerSeries.coeff 0 (germ t h))=_
  rw [germ_constant]
  simp

theorem test_linear (t : Trace I F) (h : originDen t≠0) (x : I → F) :
    testValues t x 1=MvPolynomial.eval x (linearPart t) := by
  rw [testValues,eval_formal,RegularTraceCircuit.compile_correct 1 t h]
  change MvPolynomial.eval x (PowerSeries.coeff 1 (germ t h))=_
  rw [germ_linear]

variable [Fintype I] [DecidableEq I]

noncomputable def check (t : Trace I F) (i : I) : Prop :=
  testValues t (fun _ => 0) 0=0 ∧
    ∀ j, testValues t (basisPoint j) 1=if i=j then 1 else 0

theorem check_iff (t : Trace I F) (h : originDen t≠0) (i : I) :
    check t i ↔ PowerSeries.coeff 0 (germ t h)=0 ∧
      PowerSeries.coeff 1 (germ t h)=MvPolynomial.X i := by
  rw [port_test]
  simp only [check,test_zero t h,test_linear t h]
  simp [h]

omit [DecidableEq I] in
/-- The same compiled graph is evaluated at the origin and at each basis
point. This is an arithmetic gate-evaluation count; scalar encodings and
field operations are supplied by the chosen uniform implementation. -/
theorem check_cost (t : Trace I F) :
    (Fintype.card I+1)*(RegularTraceCircuit.compile 1 t).gates≤
      (Fintype.card I+1)*(32*t.length+20) := by
  apply Nat.mul_le_mul_left
  have h := RegularTraceCircuit.compile_cost 1 t
  nlinarith

#print axioms map_evaluation
#print axioms eval_formal
#print axioms test_zero
#print axioms test_linear
#print axioms check_iff
#print axioms check_cost

end Paper7.RegularPortCertificate
