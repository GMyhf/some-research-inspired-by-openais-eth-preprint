import Paper7.ArithmeticCompilation
import Paper7.TraceTransfer
import Mathlib.Algebra.MvPolynomial.Funext

/-! Costed degree-component compilation from an actual rational program.
The geometric sum uses binary shared powering, not a linear-size formula.
All input and constant instructions are included in the displayed bound. -/

namespace Paper7.DivisionElimination

open SharedCircuit ArithmeticCompilation MvPolynomial
open scoped BigOperators

variable {I F : Type*} [Field F]

def prelude (a : I → F) {n : ℕ} (p : Program (ArithGate I F) n)
    (u v : Fin n) (c : F) : Program (ArithGate I F) ((shift a p).length+4) :=
  .push (.push (.push (.push (shift a p).body (.constant c))
    (.mul 0 ((shift a p).port v).succ)) (.oneMinus 0))
    (.mul 2 ((shift a p).port u).succ.succ.succ)

theorem prelude_numerator (a : I → F) {n : ℕ} (p : Program (ArithGate I F) n)
    (u v : Fin n) (c : F) :
    (prelude a p u v c).formal.values X 0 =
      C c * DegreeComponent.translate a (p.formal.values X u) := by
  change C c * (shift a p).body.formal.values X ((shift a p).port u) = _
  rw [shift_formal]

theorem prelude_residual (a : I → F) {n : ℕ} (p : Program (ArithGate I F) n)
    (u v : Fin n) (c : F) :
    (prelude a p u v c).formal.values X 1 =
      1-C c * DegreeComponent.translate a (p.formal.values X v) := by
  change 1-C c * (shift a p).body.formal.values X ((shift a p).port v) = _
  rw [shift_formal]

structure Output (I F : Type*) where
  length : ℕ
  body : Program (ArithGate I F) length
  port : Fin length

def componentCircuit (a : I → F) {n : ℕ} (p : Program (ArithGate I F) n)
    (u v : Fin n) (c : F) (d : ℕ) : Output I F :=
  let g := geometric (prelude a p u v c) 1 (d+1)
  ⟨g.length+1,.push g.body (.mul (g.old 0) g.sum),0⟩

theorem component_cost (a : I → F) {n : ℕ} (p : Program (ArithGate I F) n)
    (u v : Fin n) (c : F) (d : ℕ) :
    (componentCircuit a p u v c d).length ≤ 3*n+7+5*(d+1).size := by
  have hg := geometric_cost (prelude a p u v c) 1 (d+1)
  have hs := shift_cost a p
  dsimp only [componentCircuit]
  omega

theorem component_polynomial (a : I → F) {n : ℕ} (p : Program (ArithGate I F) n)
    (u v : Fin n) (c : F) (d : ℕ) :
    (componentCircuit a p u v c d).body.formal.values X (componentCircuit a p u v c d).port =
      C c*DegreeComponent.translate a (p.formal.values X u) *
        ∑ j ∈ Finset.range (d+1), (1-C c*DegreeComponent.translate a (p.formal.values X v))^j := by
  have hg := geometric_correct C (prelude a p u v c) 1 (d+1) (X : I → MvPolynomial I F)
  change (geometric (prelude a p u v c) 1 (d+1)).body.formal.values X
      ((geometric (prelude a p u v c) 1 (d+1)).old 0) *
    (geometric (prelude a p u v c) 1 (d+1)).body.formal.values X
      (geometric (prelude a p u v c) 1 (d+1)).sum = _
  have ho : (geometric (prelude a p u v c) 1 (d+1)).body.formal.values X
      ((geometric (prelude a p u v c) 1 (d+1)).old 0) = (prelude a p u v c).formal.values X 0 := hg.1 0
  have hs : (geometric (prelude a p u v c) 1 (d+1)).body.formal.values X
      (geometric (prelude a p u v c) 1 (d+1)).sum =
        ∑ j ∈ Finset.range (d+1), ((prelude a p u v c).formal.values X 1)^j := hg.2.2.2.2
  rw [ho,hs,prelude_numerator,prelude_residual]

/-- Full same-field division elimination at a witnessed legal base point.
The output may contain other homogeneous degrees; the indicated component
is exactly the target. -/
theorem component_correct (a : I → F) {n : ℕ} (p : Program (ArithGate I F) n)
    (u v : Fin n) (H : MvPolynomial I F) (d : ℕ)
    (hH : H.IsHomogeneous d)
    (hAB : p.formal.values X u = H*p.formal.values X v)
    (hB : eval a (p.formal.values X v) ≠ 0) :
    ∃ Q : Output I F, Q.length ≤ 3*n+7+5*(d+1).size ∧
      homogeneousComponent d (Q.body.formal.values X Q.port) = H := by
  refine ⟨componentCircuit a p u v (eval a (p.formal.values X v))⁻¹ d,
    component_cost ..,?_⟩
  rw [component_polynomial]
  exact DegreeComponent.geometric_component _ _ _ a d hH hAB hB

/-- A formally correct trace plus one actual successful execution supplies
all hypotheses, including the base point and denominator nonvanishing. -/
theorem realized_trace_component (t : RationalCircuit.Trace I F)
    (H : MvPolynomial I F) (d : ℕ) (hH : H.IsHomogeneous d)
    (hformal : t.num = H*t.den) (a : I → F) (y : F) (ha : t.run a = some y) :
    ∃ Q : Output I F, Q.length ≤ 12*t.length+10+5*(d+1).size ∧
      homogeneousComponent d (Q.body.formal.values X Q.port) = H := by
  obtain ⟨Q,hQ,hHout⟩ := component_correct a (RationalCircuit.compile t.program).body
    ((RationalCircuit.compile t.program).numerator t.output)
    ((RationalCircuit.compile t.program).denominator t.output) H d hH hformal
    (t.run_polynomials a y ha).1
  have hc := RationalCircuit.cleared_cost t.program
  refine ⟨Q,?_,hHout⟩
  omega

/-- A formally nonzero denominator suffices over an infinite field.
The selected scalar point is not required to be efficiently discoverable. -/
theorem infinite_field_component [Infinite F] (t : RationalCircuit.Trace I F)
    (H : MvPolynomial I F) (d : ℕ) (hH : H.IsHomogeneous d)
    (hformal : t.num = H*t.den) (hden : t.den ≠ 0) :
    ∃ Q : Output I F, Q.length ≤ 12*t.length+10+5*(d+1).size ∧
      homogeneousComponent d (Q.body.formal.values X Q.port) = H := by
  classical
  have hpoint : ∃ a : I → F, eval a t.den ≠ 0 := by
    by_contra! h
    exact hden (MvPolynomial.funext fun x => by simp [h x])
  obtain ⟨a,ha⟩ := hpoint
  obtain ⟨Q,hQ,hHout⟩ := component_correct a (RationalCircuit.compile t.program).body
    ((RationalCircuit.compile t.program).numerator t.output)
    ((RationalCircuit.compile t.program).denominator t.output) H d hH hformal ha
  have hc := RationalCircuit.cleared_cost t.program
  refine ⟨Q,?_,hHout⟩
  omega

/-- Determining-domain transfer retains an actually used branch and charges
all instructions of the constructed division-free output. -/
theorem determining_component {T : Type*} [Fintype T]
    (D : Set (I → F)) (hD : TraceTransfer.Determining D)
    (allowed : T → Set (I → F)) (traces : T → RationalCircuit.Trace I F)
    (H : MvPolynomial I F) (d : ℕ) (hH : H.IsHomogeneous d)
    (cover : ∀ x ∈ D, ∃ t, x ∈ allowed t)
    (correct : ∀ t x, x ∈ D → x ∈ allowed t → (traces t).run x = some (eval x H)) :
    ∃ t : T, (∃ a ∈ D, a ∈ allowed t) ∧
      ∃ Q : Output I F, Q.length ≤ 12*(traces t).length+10+5*(d+1).size ∧
        homogeneousComponent d (Q.body.formal.values X Q.port) = H := by
  obtain ⟨t,⟨a,ha,hat⟩,_,hformal,_⟩ :=
    TraceTransfer.determining_trace D hD allowed traces H cover correct
  exact ⟨t,⟨a,ha,hat⟩,realized_trace_component (traces t) H d hH hformal a
    (eval a H) (correct t a ha hat)⟩

/-- End-to-end finite-grid implication: one numerical cover yields a small
division-free circuit for the target degree component. -/
theorem grid_component [Finite I] {T : Type*} [Fintype T]
    (S : I → Finset F) (allowed : T → Set (I → F))
    (traces : T → RationalCircuit.Trace I F) (H : MvPolynomial I F) (d : ℕ)
    (hH : H.IsHomogeneous d) (bound : I → ℕ)
    (hdegree : ∀ t i, ((traces t).num-H*(traces t).den).degreeOf i ≤ bound i)
    (hsize : ∀ i, Fintype.card T*bound i < (S i).card)
    (cover : ∀ x, (∀ i, x i ∈ S i) → ∃ t, x ∈ allowed t)
    (correct : ∀ t x, (∀ i, x i ∈ S i) → x ∈ allowed t →
      (traces t).run x = some (eval x H)) :
    ∃ t : T, (∃ a, (∀ i, a i ∈ S i) ∧ a ∈ allowed t) ∧
      ∃ Q : Output I F, Q.length ≤ 12*(traces t).length+10+5*(d+1).size ∧
        homogeneousComponent d (Q.body.formal.values X Q.port) = H := by
  obtain ⟨t,⟨a,ha,hat⟩,_,hformal,_⟩ :=
    TraceTransfer.grid_trace S allowed traces H bound hdegree hsize cover correct
  exact ⟨t,⟨a,ha,hat⟩,realized_trace_component (traces t) H d hH hformal a
    (eval a H) (correct t a ha hat)⟩

#print axioms component_cost
#print axioms component_polynomial
#print axioms component_correct
#print axioms realized_trace_component
#print axioms infinite_field_component
#print axioms determining_component
#print axioms grid_component

end Paper7.DivisionElimination
