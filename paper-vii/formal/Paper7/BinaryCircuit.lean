import Paper7.AlgebraBinarySharing
import Paper7.HomogeneousCompilation

namespace Paper7.BinaryCircuit

open TreeDescent HomogeneousCompilation BalancedFactors BalancedFactors.BinarySharing MvPolynomial
open scoped BigOperators

variable {I O G K : Type} [Field K]

theorem wire_reach (x : I → MvPolynomial G K) (w : Wire K I) :
    Reach x (w.evalMap C x) := by
  cases w with
  | inl i => exact Or.inl ⟨i,rfl⟩
  | inr a => exact Or.inr (by simp [Wire.evalMap])

theorem extension (c : Circuit K I O) (x : I → MvPolynomial G K) :
    Extends x (c.evalMap C x) c.gates := by
  induction c with
  | wiring w => exact free (fun o => wire_reach x (w o))
  | gate op a b =>
    cases op
    · exact operation .add (wire_reach x a) (wire_reach x b)
    · exact operation .mul (wire_reach x a) (wire_reach x b)
  | seq p q hp hq => exact thenDo (hp x) (hq (p.evalMap C x))
  | par p q hp hq => exact together (hp x) (hq x)
  | @bundle I n cs ih =>
    exact bundle n (fun i => (cs i).evalMap C x ())
      (fun i => (cs i).gates) (fun i => ih i x)

theorem known (c : Circuit K I O) (x : I → MvPolynomial G K)
    (hx : ∀ i,(x i).totalDegree≤1) : Known (c.evalMap C x) c.gates := by
  have start : Known (Sum.elim (fun _ : Unit => (0:MvPolynomial G K)) x) 0 := by
    refine ⟨0,Nat.le_refl 0,.empty,?_,?_⟩
    · exact Sum.elim (fun _ => .leaf ⟨0,by simp⟩) (fun i => .leaf ⟨x i,hx i⟩)
    · rintro (_|i) <;> rfl
  have hh := extension c x Unit 0 (fun _ => 0) start
  rw [Nat.zero_add] at hh
  exact select hh (fun o => Or.inl ⟨.inr o,rfl⟩)

theorem output (c : Circuit K I O) (x : I → MvPolynomial G K)
    (hx : ∀ i,(x i).totalDegree≤1) (o : O) (d : ℕ) :
    coefficients d (c.evalMap C x o)∈binaryOutputs G K d c.gates := by
  obtain ⟨n,hn,p,r,hr⟩ := known c x hx
  exact ⟨n,hn,p,r o,(congrArg (coefficients d) (hr o)).symm⟩

#print axioms extension
#print axioms known
#print axioms output

end Paper7.BinaryCircuit
