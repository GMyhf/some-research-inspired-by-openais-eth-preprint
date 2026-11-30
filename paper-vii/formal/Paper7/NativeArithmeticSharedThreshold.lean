import Paper7.NativeArithmeticSharedOutput
import Paper7.SharedCircuitInputs
import Paper7.NativeArithmeticCountQuery

/-! The original arbitrary shared circuit compiles to the actual weight
file while the fresh threshold inputs are excluded from all source gates. -/
namespace Paper7.NativeArithmeticFile.Shared
open FinitePrecision SharedCircuit
open scoped BigOperators

def weightFile (w n : ℕ) {g : ℕ} (p : Program (ArithGate (Fin n) (Word w)) g) (o : Fin g):=
  outputFile w (n+w) (p.renameInputs (Fin.castAdd w)) o

theorem weight_length (w n : ℕ) {g : ℕ} (p : Program (ArithGate (Fin n) (Word w)) g) (o : Fin g) :
    (weightFile w n p o).length=2*g+1:=output_length ..

theorem weight_valid (w n : ℕ) {g : ℕ} (p : Program (ArithGate (Fin n) (Word w)) g) (o : Fin g) :
    Valid (NativeBoolean.Evaluation.base (n+w)) (weightFile w n p o):=output_valid ..

theorem weight_value (w n : ℕ) {g : ℕ} (p : Program (ArithGate (Fin n) (Word w)) g) (o : Fin g)
    (x : Fin n→Bool) (y : Fin w→Bool) :
    Threshold.value w n (weightFile w n p o) x y=p.values (NativeBoolean.bit ∘ x) o:=by
  have h:=output_value w (n+w) (p.renameInputs (Fin.castAdd w)) o (Threshold.inputs x y)
  change Threshold.value w n (weightFile w n p o) x y=_ at h
  rw [renamed_values] at h
  have same : (NativeBoolean.bit (R:=Word w) ∘ Threshold.inputs x y) ∘ Fin.castAdd w=NativeBoolean.bit ∘ x:=by
    funext i
    simp only [Function.comp_apply,Threshold.inputs,Fin.append_left]
  rw [same] at h
  exact h

theorem weighted_query :
    ∃C e K d : ℕ,∀(w n g : ℕ) (p : Program (ArithGate (Fin n) (Word w)) g) (o : Fin g) (N : ℕ),
      n+w≤N → 2*g+1≤N →
      let ps:=weightFile w n p o
      let T:=C*(N+1)^e
      Nat.card {z : Fin (n+w+(Threshold.block w n ps N T).gates)→Bool //
        DefinitionalCNF.Holds (Threshold.query w n ps N T) z}=∑x,(p.values (NativeBoolean.bit ∘ x) o).val ∧
      (Nat.card {z : Fin (n+w+(Threshold.block w n ps N T).gates)→Bool //
        DefinitionalCNF.Holds (Threshold.query w n ps N T) z}:Word w)=∑x,p.values (NativeBoolean.bit ∘ x) o ∧
      (Threshold.block w n ps N T).gates≤K*(N+1)^d ∧
      (Threshold.query w n ps N T).length≤4*K*(N+1)^d+1 ∧
      ∀c∈Threshold.query w n ps N T,c.length≤3 := by
  obtain ⟨C,e,K,d,works⟩:=Threshold.weighted_query
  refine ⟨C,e,K,d,?_⟩
  intro w n g p o N hn hg
  exact works w n (weightFile w n p o) N hn (by rw [weight_length];exact hg)
    (weight_valid w n p o) (fun x=>p.values (NativeBoolean.bit ∘ x) o) (weight_value w n p o)

#print axioms weighted_query
end Paper7.NativeArithmeticFile.Shared
