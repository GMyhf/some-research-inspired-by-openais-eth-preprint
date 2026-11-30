import Paper7.DegreeThreePlaneMatrixDrawing
import Paper7.DegreeThreeSharpMemberFile

/-! Parsimonious ordinary hardness and membership for the literal
cycle-counting problem on planar, loopless, total-degree-three input
matrices. The reduction always produces an instance with at least six
vertices, as required by the permission family. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.MatrixDrawing
open NativeDfsControl.Files NativeValueOracle CircuitLanguages CircuitLanguages.Preparation
open ReductionLanguages PermissionBridgeOrdinary

private theorem has_row (D : Verifier) (k d : ℕ) (x : Input) :
    0 < (ExactVerifier.target D k d x).m := by
  unfold ExactVerifier.target
  split <;> change 0 < ExactGate.clauses _ _ <;> unfold ExactGate.clauses <;> omega

def host (p : Compiler.Input) : SharpMembership.Host :=
  ⟨(Numeric.result p.T).allowed, Numeric.positive p.T⟩

def admissible (p : SharpMembership.Host) : Prop :=
  6 ≤ p.graph.n ∧ (∀ v, p.graph.edge v v = false) ∧
    (∀ v, PermissionPureVertices.degree (MatrixArcs.arcs p.graph) v ≤ 3) ∧ Planar (graph p.graph)

theorem parsimonious {f : Input → ℕ} (hf : SharpP f) :
    ∃ a : Input → SharpMembership.Host, Prints Fields.bits (fun x => (a x).raw) ∧
      ∀ x, admissible (a x) ∧ Nat.card (a x).Cycles = f x := by
  obtain ⟨D, k, d, computes⟩ := hf
  let table := ExactVerifier.target D k d
  refine ⟨fun x => host (table x), (ExactVerifier.original D k d).then_
    ((Capped.totalize PlaneCross.Address.original).reindex table), ?_⟩
  intro x
  have live := ExactVerifier.live D k d x
  exact ⟨⟨large (table x).T (has_row D k d x), loopless _, degree _, planar _ live⟩,
    (Nat.card_congr (Numeric.models (table x).T live)).symm.trans
      ((ExactVerifier.counted D k d x).trans (computes x).symm)⟩

theorem complete : ∃ F : Input → ℕ, SharpP F ∧
    (∀ p : SharpMembership.Host, F (Fields.word p.raw) = Nat.card p.Cycles) ∧
    ∀ f : Input → ℕ, SharpP f → ∃ a : Input → SharpMembership.Host,
      Prints Fields.bits (fun x => (a x).raw) ∧
        ∀ x, admissible (a x) ∧ F (Fields.word (a x).raw) = f x := by
  obtain ⟨F, inClass, evaluates⟩ := SharpMembership.original
  refine ⟨F, inClass, evaluates, ?_⟩
  intro f hf
  obtain ⟨a, file, gives⟩ := parsimonious hf
  exact ⟨a, file, fun x => ⟨(gives x).1, (evaluates (a x)).trans (gives x).2⟩⟩

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.MatrixDrawing
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.MatrixDrawing.parsimonious
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.MatrixDrawing.complete
