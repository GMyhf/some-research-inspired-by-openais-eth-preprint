import Paper7.FeatureCompilerMap
import Paper7.ArithmeticProjection
import Paper7.CircuitBasechange
import Paper7.FinitePrecisionFeatureWidth

/-! U2 applies the given lower bound to the actual AL1 output circuit.
A p-projection is a free wiring. A general substitution is a real shared
producer circuit, composed once and charged for all its gates. -/

namespace Paper7.FeatureInterface

open SharedCircuit TreeDescent MvPolynomial
open scoped BigOperators

variable {B I J K : Type} [Field K] [DecidableEq B] [Fintype B]

def Lower (P : MvPolynomial I K) (b : ℕ) : Prop :=
  ∀ c : Circuit K I Unit, c.evalMap C X () = P → b ≤ c.gates

noncomputable def weightedPolynomial (v : (B → Bool) → K) : MvPolynomial (B×Bool) K :=
  ∑ x, (∏ i, X (i,x i))*C (v x)

theorem evaluated_map {R S : Type*} [CommRing R] [CommRing S]
    {V O : Type} (f : R →+* S) (c : Circuit R V O) (x : V → S) (o : O) :
    FiniteArithmetic.evaluate (FiniteArithmetic.circuitMap f c) x o = c.evalMap f x o := by
  induction c with
  | wiring w => cases h : w o <;> simp [FiniteArithmetic.evaluate,FiniteArithmetic.circuitMap,FiniteArithmetic.wireMap,Circuit.evalMap,Wire.evalMap,h]
  | gate op a b => cases op <;> cases a <;> cases b <;> rfl
  | seq p q hp hq =>
    change FiniteArithmetic.evaluate (FiniteArithmetic.circuitMap f q)
      (FiniteArithmetic.evaluate (FiniteArithmetic.circuitMap f p) x) o = _
    rw [funext (hp x),hq]
    rfl
  | par p q hp hq => cases o <;> simp [FiniteArithmetic.circuitMap,FiniteArithmetic.evaluate,Circuit.evalMap,hp,hq]
  | bundle ps ih => exact ih o x ()

theorem original_polynomial {d n : ℕ} (p : Program (FeatureProgram.Gate B K d) n)
    (o : Fin n) (j : Fin d) (c : (B → Bool) → K)
    (correct : ∀ x, FeatureProgram.values p x o j = c x) :
    (FeatureCompiler.weighted p o j).evalMap C X () = weightedPolynomial c := by
  have hh := FeatureCompilerMap.formal_weighted p o j
  rw [evaluated_map] at hh
  simpa only [weightedPolynomial,correct] using hh

def bound (s r d w : ℕ) := 16*(s+1)*(r+1)*(d+1)^3*2^w

theorem projection_bound {d n b : ℕ} (p : Program (FeatureProgram.Gate B K d) n)
    (o : Fin n) (j : Fin d) (c : (B → Bool) → K)
    (correct : ∀ x, FeatureProgram.values p x o j = c x)
    (pin : B×Bool → Wire K I)
    (hard : Lower (ArithmeticProjection.project pin (weightedPolynomial c)) b) :
    b ≤ bound n (Fintype.card B) d (FeatureContexts.width (FeatureProgram.erase p)) := by
  have hl := hard (ArithmeticProjection.circuit pin (FeatureCompiler.weighted p o j)) (by
    rw [ArithmeticProjection.correct,original_polynomial p o j c correct])
  rw [ArithmeticProjection.cost] at hl
  exact hl.trans (FeatureCompiler.weighted_cost p o j)

noncomputable def substitution (producer : Circuit K I J) :
    MvPolynomial J K →+* MvPolynomial I K :=
  eval₂Hom C (producer.evalMap C X)

theorem composition (producer : Circuit K I J) (consumer : Circuit K J Unit) :
    (Circuit.seq producer consumer).evalMap C X () =
      substitution producer (consumer.evalMap C X ()) := by
  have hh := BooleanSelectors.map_eval (substitution producer) C consumer X ()
  have hc : (substitution producer).comp C = C := by ext z; simp [substitution]
  have hx : substitution producer ∘ X = producer.evalMap C X := by funext z; simp [substitution]
  rw [hc,hx] at hh
  exact hh.symm

theorem substitution_bound {d n b k : ℕ} (p : Program (FeatureProgram.Gate B K d) n)
    (o : Fin n) (j : Fin d) (c : (B → Bool) → K)
    (correct : ∀ x, FeatureProgram.values p x o j = c x)
    (producer : Circuit K I (B×Bool)) (paid : producer.gates ≤ k)
    (hard : Lower (substitution producer (weightedPolynomial c)) b) :
    b ≤ bound n (Fintype.card B) d (FeatureContexts.width (FeatureProgram.erase p))+k := by
  have hl := hard (.seq producer (FeatureCompiler.weighted p o j)) (by
    rw [composition,original_polynomial p o j c correct])
  change b ≤ producer.gates+(FeatureCompiler.weighted p o j).gates at hl
  have hc := FeatureCompiler.weighted_cost p o j
  change (FeatureCompiler.weighted p o j).gates ≤ bound _ _ _ _ at hc
  omega

omit [Field K] in
theorem computed_width {d n : ℕ} (p : Program (FeatureProgram.Gate B K d) n) :
    (FeaturePass.computeWidth (FeatureProgram.erase p)).value =
      FeatureContexts.width (FeatureProgram.erase p) ∧
    (FeaturePass.computeWidth (FeatureProgram.erase p)).touches ≤ 17*Fintype.card B*n :=
  FeaturePass.width_algorithm _

end Paper7.FeatureInterface

#print axioms Paper7.FeatureInterface.projection_bound
#print axioms Paper7.FeatureInterface.substitution_bound
