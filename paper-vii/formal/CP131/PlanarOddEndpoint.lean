import CP131.PlanarHamiltonianEndpoints
import Paper7.DegreeThreeOddComplete
import Paper7.NativeDfsPrintedCharge

/-! Odd counts and ordinary binary recovery on the planar endpoint reduction. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint

open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeValueOracle
open NativeDfsControl.Files PlaneDrawing PlaneDrawing.MatrixDrawing

/-- The original odd, subcubic endpoint promise, extended by a drawing of its true matrix cells. -/
abbrev Query := {q : OddCore.Query // Planar (graph q.graph.graph)}
def Query.raw (q : Query) := q.val.raw
def Query.value (q : Query) := q.val.value

theorem original {f : Input → ℕ} (hf : SharpP f) :
    ∃ a : Input → Query, Prints Fields.bits (fun x => (a x).raw) ∧
      (∃ C e : ℕ, ∀ x, (a x).raw.length ≤ C * ((Fields.bits x).length + 1) ^ e) ∧
      (∀ x, Shape (a x).val.graph ∧ (a x).value = 2 * f x + 1 ∧
        Odd (a x).value ∧ 0 < (a x).value ∧ ((a x).value - 1) / 2 = f x) ∧
      Prints (fun x => Fields.natField (a x).value) (fun x => Fields.natField (f x)) := by
  obtain ⟨b, file, sem⟩ := parsimonious (OddVerifier.closure hf)
  have parity (x : Input) : Odd (OddCore.count (b x)) := ⟨f x, (sem x).2⟩
  let a : Input → Query := fun x =>
    ⟨⟨b x, (sem x).1.distinct, fun v => ((sem x).1.degrees v).1.le, parity x⟩,
      (sem x).1.planar⟩
  have exact_ (x : Input) : (a x).value = 2 * f x + 1 := (sem x).2
  refine ⟨a, file, file.size_bound, ?_, ?_⟩
  · intro x
    refine ⟨(sem x).1, exact_ x, parity x, ?_, ?_⟩ <;> rw [exact_ x] <;> omega
  · have same : (fun x => Fields.natField (a x).value) =
        (fun x => Fields.natField (2 * f x + 1)) :=
      funext fun x => congrArg Fields.natField (exact_ x)
    rw [same]
    exact OddBinary.recovery.reindex f

theorem complete (counter : Prints Query.raw (fun q => Fields.natField q.value)) : CountsInFP := by
  intro f hf
  obtain ⟨a, file, _, _, recover⟩ := original hf
  exact (file.then_ (counter.reindex a)).then_ recover

end Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint

#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Query
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Query.raw
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Query.value
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.original
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.complete
