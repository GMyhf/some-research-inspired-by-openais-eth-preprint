import Paper7.UniversalNamed
import Paper7.VerifierFamilies
import Paper7.VPInVNP

namespace Paper7.UniversalProjection

open TreeDescent MvPolynomial UniversalNamed AlgebraicFamilies VerifierFamilies
open scoped Classical

variable {I K : Type} [Fintype I] [Field K]

noncomputable def wires (c : TruthComposition.Circuit I) :
    UniversalExecution.Input (size c)×Bool → Wire K (I×Bool) :=
  fun z => match z.1 with
  | .inl j => .inr (if z.2=descriptor c j then 1 else 0)
  | .inr j => if h : ∃ i,embed c i=j then .inl (h.choose,z.2) else .inr (if z.2 then 0 else 1)

theorem wire_value (c : TruthComposition.Circuit I) (j : UniversalExecution.Input (size c)) (b : Bool) :
    Wire.evalMap C X (wires (K:=K) c (j,b))=
      VerifierSoft.pinned (descriptor c) (InjectionPins.weights (embed c)
        (fun i b => (X (i,b) : MvPolynomial (I×Bool) K))) j b := by
  cases j with
  | inl j =>
    by_cases h : b=descriptor c j <;> simp [wires,Wire.evalMap,VerifierSoft.pinned,h]
  | inr j =>
    by_cases h : ∃ i,embed c i=j
    · simp [wires,InjectionPins.weights,Wire.evalMap,VerifierSoft.pinned,h]
    · cases b <;> simp [wires,InjectionPins.weights,Wire.evalMap,VerifierSoft.pinned,h]

theorem polynomial (c : TruthComposition.Circuit I) :
    ArithmeticProjection.project (wires (K:=K) c) ((E K).polynomial (size c))=
      VerifierSoft.polynomial (R:=K) c.eval := by
  change eval₂ C (fun z => Wire.evalMap C X (wires c z))
      (VerifierSoft.polynomial (R:=K) (UniversalOutput.verifier (size c)).eval)=_
  have hw : (fun z => Wire.evalMap C X (wires (K:=K) c z))=
      (fun z => VerifierSoft.pinned (descriptor c)
        (InjectionPins.weights (embed c) (fun i b => (X (i,b) : MvPolynomial (I×Bool) K))) z.1 z.2) := by
    funext z
    exact wire_value c z.1 z.2
  rw [hw,VerifierSoft.apply_polynomial,VerifierSoft.pin_count,
    InjectionPins.count (embed c) (embed_injective c)]
  apply congrArg (fun f => VerifierSoft.count f (fun i b => (X (i,b) : MvPolynomial (I×Bool) K)))
  funext x
  exact universal c x

noncomputable def projection (b : BooleanFamily) (hb : b.Polynomial) : Projection (soft (K:=K) b) (E K) where
  index n := size (b.circuit n)
  bounded := PolynomialBounds.mono (fun n => size_bound (b.circuit n))
    (PolynomialBounds.add (PolynomialBounds.add (PolynomialBounds.mul (PolynomialBounds.const 49) hb.2) hb.1)
      (PolynomialBounds.const 1))
  wires n := wires (b.circuit n)
  correct n := polynomial (b.circuit n)

def AllVerifierSoft (K : Type) [Field K] : Prop :=
  ∀ b : BooleanFamily,b.Polynomial → VP (soft (K:=K) b)

theorem universal_equivalence : VP (E K) ↔ AllVerifierSoft K := by
  constructor
  · intro h b hb
    exact projection_VP (projection b hb) (soft_pfamily b hb) h
  · intro h
    exact h VerifierFamilies.universal universal_polynomial

theorem equality_implies_all (h : Equality K) : AllVerifierSoft K := by
  intro b hb
  exact (h _).mpr (soft_VNP b hb)

#print axioms polynomial
#print axioms projection
#print axioms universal_equivalence

end Paper7.UniversalProjection
