import Paper7.AlgebraicFamilies
import Paper7.VerifierSoftDegree

namespace Paper7.VerifierFamilies

open AlgebraicFamilies PolynomialBounds MvPolynomial
open scoped BigOperators Classical

structure BooleanFamily where
  Var : ℕ → Type
  finite : ∀ n,Fintype (Var n)
  circuit : ∀ n,TruthComposition.Circuit (Var n)

attribute [instance] BooleanFamily.finite

def BooleanFamily.Polynomial (b : BooleanFamily) : Prop :=
  Bounded (fun n => Fintype.card (b.Var n)) ∧ Bounded (fun n => (b.circuit n).length)

variable {K : Type} [Field K]

noncomputable def soft (b : BooleanFamily) : Family K where
  Var n := b.Var n×Bool
  finite _ := inferInstance
  polynomial n := VerifierSoft.polynomial (R:=K) (b.circuit n).eval

theorem soft_pfamily (b : BooleanFamily) (hb : b.Polynomial) : PFamily (soft (K:=K) b) := by
  constructor
  · simpa only [soft,Fintype.card_prod,Fintype.card_bool] using PolynomialBounds.mul hb.1 (PolynomialBounds.const 2)
  · exact PolynomialBounds.mono (fun n => VerifierSoftDegree.degree (K:=K) (b.circuit n).eval) hb.1

noncomputable def cnfWitness (b : BooleanFamily) : Witness (soft (K:=K) b) where
  Aux n := b.Var n⊕Fin (b.circuit n).length
  finite _ := inferInstance
  circuit n := (CNFArithmeticWitness.witness (R:=K)
    (TruthCNF.withOutput (b.circuit n).body (b.circuit n).output) Sum.inl).compile

theorem soft_VNP (b : BooleanFamily) (hb : b.Polynomial) : VNP (soft (K:=K) b) := by
  refine ⟨soft_pfamily b hb,cnfWitness b,?_,?_,?_,?_⟩
  · simpa only [cnfWitness,Fintype.card_sum,Fintype.card_fin] using PolynomialBounds.add hb.1 hb.2
  · apply PolynomialBounds.mono (fun n => VerifierSoftDegree.gate_bound (K:=K) (b.circuit n))
    exact PolynomialBounds.add (PolynomialBounds.add (PolynomialBounds.mul (PolynomialBounds.const 48) hb.2)
      (PolynomialBounds.mul (PolynomialBounds.const 6) hb.1)) (PolynomialBounds.const 13)
  · apply PolynomialBounds.mono (fun n => VerifierSoftDegree.degree_bound (K:=K) (b.circuit n))
    exact PolynomialBounds.add (PolynomialBounds.add (PolynomialBounds.mul (PolynomialBounds.const 12) hb.2)
      (PolynomialBounds.mul (PolynomialBounds.const 2) hb.1)) (PolynomialBounds.const 3)
  · intro n
    have hh := VerifierSoft.witness_symbolic (R:=K) (b.circuit n)
    apply Eq.trans ?_ hh
    apply Finset.sum_congr
    · ext y; simp [cnfWitness]
    · intro y _
      simp only [cnfWitness,CNFArithmeticWitness.assignment,BooleanSection.bitValue,apply_ite,map_one,map_zero]
      apply congrArg (fun x => (CNFArithmeticWitness.witness (R:=K)
        (TruthCNF.withOutput (b.circuit n).body (b.circuit n).output) Sum.inl).compile.evalMap C x ())
      funext z
      rcases z with ⟨i,a⟩ | j <;> rfl

def universal : BooleanFamily where
  Var := UniversalExecution.Input
  finite _ := inferInstance
  circuit := UniversalOutput.verifier

theorem universal_polynomial : universal.Polynomial :=
  ⟨UniversalSize.inputs_bounded,UniversalSize.verifier_bounded⟩

noncomputable def E (K : Type) [Field K] : Family K := soft universal

theorem E_in_VNP : VNP (E K) := soft_VNP universal universal_polynomial

#print axioms soft_VNP
#print axioms E_in_VNP

end Paper7.VerifierFamilies
