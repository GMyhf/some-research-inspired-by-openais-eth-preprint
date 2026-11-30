import Paper7.UniversalProjection
import Paper7.HamiltonianFamily
import Paper7.MatchingCircuit

/-! The actual Hamiltonian polynomial projects to the constructed
universal verifier family. Classical VNP completeness is a separately
named mathematical input; this file introduces no axiom. -/

namespace Paper7.HamiltonianUniversal

open AlgebraicFamilies VerifierFamilies MvPolynomial TreeDescent
open scoped Classical BigOperators

def graph (n : ℕ) : Fin (n+1) → Fin (n+1) → Bool := fun _ _ => true

noncomputable def boolean : BooleanFamily where
  Var n := PermanentEncoding.Edge (graph n)
  finite _ := inferInstance
  circuit n := MatchingCircuit.hamiltonian (PermanentEncoding.src (graph n))
    (GraphEdgeLists.out (graph n)) (GraphEdgeLists.incoming (graph n)) 0

theorem input_card (n : ℕ) : Fintype.card (boolean.Var n)≤(n+1)^2 := by
  have h := Fintype.card_le_of_injective
    (fun e : PermanentEncoding.Edge (graph n) => e.val) Subtype.val_injective
  simpa [boolean,pow_two] using h

theorem gate_bound (n : ℕ) : (boolean.circuit n).length≤40*(n+2)^3 :=
  MatchingCircuit.actual_cubic (graph n) 0

theorem polynomial_boolean : boolean.Polynomial := by
  constructor
  · exact PolynomialBounds.mono input_card
      (PolynomialBounds.power (PolynomialBounds.add PolynomialBounds.identity (PolynomialBounds.const 1)) 2)
  · exact PolynomialBounds.mono gate_bound
      (PolynomialBounds.mul (PolynomialBounds.const 40)
        (PolynomialBounds.power (PolynomialBounds.add PolynomialBounds.identity (PolynomialBounds.const 2)) 3))

noncomputable def acceptedEquiv (n : ℕ) :
    {x : boolean.Var n → Bool // (boolean.circuit n).eval x=true} ≃
      HamiltonianWitness.CycleSet (PermanentEncoding.src (graph n)) (PermanentEncoding.dst (graph n)) where
  toFun x := by
    have h := (MatchingCircuit.hamiltonian_correct (PermanentEncoding.src (graph n))
      (PermanentEncoding.dst (graph n)) (GraphEdgeLists.out (graph n)) (GraphEdgeLists.incoming (graph n))
      (GraphEdgeLists.mem_out (graph n)) (GraphEdgeLists.mem_incoming (graph n)) 0 x.val).mp x.property
    exact ⟨⟨x.val,h.choose⟩,h.choose_spec⟩
  invFun z := ⟨z.val.val,(MatchingCircuit.hamiltonian_correct (PermanentEncoding.src (graph n))
    (PermanentEncoding.dst (graph n)) (GraphEdgeLists.out (graph n)) (GraphEdgeLists.incoming (graph n))
    (GraphEdgeLists.mem_out (graph n)) (GraphEdgeLists.mem_incoming (graph n)) 0 z.val.val).mpr
      ⟨z.val.property,z.property⟩⟩
  left_inv _ := by apply Subtype.ext; rfl
  right_inv _ := by apply Subtype.ext; apply Subtype.ext; rfl

variable {K : Type} [Field K]

noncomputable def HC (K : Type) [Field K] : Family K where
  Var n := Fin (n+1)×Fin (n+1)
  finite _ := inferInstance
  polynomial n := HamiltonianPolynomial.polynomial (graph n) X

theorem count_value {R : Type} [CommRing R] (n : ℕ) (w : Fin (n+1)×Fin (n+1) → R) :
    VerifierSoft.count (boolean.circuit n).eval (fun e b => if b then w e.val else 1)=
      HamiltonianPolynomial.polynomial (graph n) w := by
  calc
    _=∑ x : {x : boolean.Var n → Bool // (boolean.circuit n).eval x=true},
        ∏ e,if x.val e then w e.val else 1 := by
      rw [VerifierSoft.count,← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    _=∑ z : HamiltonianWitness.CycleSet (PermanentEncoding.src (graph n)) (PermanentEncoding.dst (graph n)),
        ∏ e,if z.val.val e then w e.val else 1 :=
      Fintype.sum_equiv (acceptedEquiv n) _ _ (fun _ => rfl)
    _=_ := HamiltonianPolynomial.cycle_sum (graph n) w

noncomputable def hardWires (n : ℕ) : boolean.Var n×Bool → Wire K (Fin (n+1)×Fin (n+1)) :=
  fun z => if z.2 then .inl z.1.val else .inr 1

theorem hard_polynomial (n : ℕ) :
    ArithmeticProjection.project (hardWires (K:=K) n) ((soft boolean).polynomial n)=
      (HC K).polynomial n := by
  change eval₂ C (fun z => Wire.evalMap C X (hardWires n z))
    (VerifierSoft.polynomial (boolean.circuit n).eval)=_
  have hw : (fun z => Wire.evalMap C X (hardWires (K:=K) n z))=
      (fun z => if z.2 then (X z.1.val : MvPolynomial (Fin (n+1)×Fin (n+1)) K) else 1) := by
    funext z
    cases h : z.2 <;> simp [hardWires,Wire.evalMap,h]
  rw [hw]
  exact (VerifierSoft.apply_polynomial (R:=K) (boolean.circuit n).eval C
    (fun (e : boolean.Var n) (b : Bool) =>
      if b then (X e.val : MvPolynomial (Fin (n+1)×Fin (n+1)) K) else 1)).trans (count_value n X)

noncomputable def toSoft : Projection (HC K) (soft boolean) where
  index := id
  bounded := PolynomialBounds.identity
  wires := hardWires
  correct := hard_polynomial

noncomputable def toUniversal : Projection (HC K) (E K) :=
  toSoft.trans (UniversalProjection.projection boolean polynomial_boolean)

theorem universal_complete (classical_HC_completeness : Complete (HC K)) : Complete (E K) :=
  complete_projection classical_HC_completeness E_in_VNP toUniversal

theorem universal_equality (classical_HC_completeness : Complete (HC K)) :
    VP (E K) ↔ Equality K :=
  complete_iff_equality (universal_complete classical_HC_completeness)

theorem all_verifiers_equality (classical_HC_completeness : Complete (HC K)) :
    UniversalProjection.AllVerifierSoft K ↔ Equality K :=
  UniversalProjection.universal_equivalence.symm.trans (universal_equality classical_HC_completeness)

#print axioms hard_polynomial
#print axioms toUniversal
#print axioms universal_complete
#print axioms all_verifiers_equality

end Paper7.HamiltonianUniversal
