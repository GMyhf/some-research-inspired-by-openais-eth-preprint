import Paper7.DegreeThreeCompilerEndpoint

/-! Parsimonious degree-three Hamiltonian endpoint-path hardness for
every genuine ordinary #P verifier. Only the original input is supplied
to one polynomial ordinary machine, and degree is read from its matrix. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Hardness
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeValueOracle NativeDfsControl.Files
open PermissionBridgeOrdinary PermissionRepairVertices
open scoped Classical

theorem original {f:Input→ℕ} (hf:SharpP f):
    ∃a:Input→ArcQuery,Prints Fields.bits (fun x=>(a x).raw) ∧
      ∀x,(a x).first≠(a x).second ∧
        (∀v,PermissionPureVertices.degree (MatrixArcs.arcs (a x).graph) v≤3) ∧
        PermissionCorePhysical.count (banned (MatrixArcs.arcs (a x).graph)) (a x).first (a x).second=f x:=by
  obtain ⟨b,file,sem⟩:=ExactVerifier.hardness hf
  refine ⟨fun x=>Compiler.Endpoint.query (b x),
    file.then_ ((Capped.totalize Compiler.Endpoint.original).reindex b),?_⟩
  intro x
  exact ⟨Compiler.Endpoint.distinct (b x),Compiler.Endpoint.degree (b x),
    (Compiler.Endpoint.counted (b x) (sem x).1).symm.trans (sem x).2⟩

theorem cycles {f:Input→ℕ} (hf:SharpP f):
    ∃a:Input→Compiler.Input,Prints Fields.bits (fun x=>(Compiler.target (a x)).allowed.raw) ∧
      ∀x,(Compiler.target (a x)).graph.Loopless ∧ (Compiler.target (a x)).graph.Subcubic ∧
        Nat.card (HamiltonianWitness.CycleSet
          (PermanentEncoding.src (Compiler.target (a x)).allowed.edge)
          (PermanentEncoding.dst (Compiler.target (a x)).allowed.edge))=f x:=by
  obtain ⟨a,file,sem⟩:=ExactVerifier.hardness hf
  refine ⟨a,file.then_ ((Capped.totalize Compiler.graph_file).reindex a),?_⟩
  intro x
  refine ⟨Compiler.loopless (a x),Compiler.subcubic (a x),?_⟩
  exact (Nat.card_congr ((Compiler.permutations (a x) (sem x).1).trans
    (Compiler.target (a x)).edgeSelections)).symm.trans (sem x).2

end Paper7.DegreeThreeHamiltonian.Hardness
#print axioms Paper7.DegreeThreeHamiltonian.Hardness.original
#print axioms Paper7.DegreeThreeHamiltonian.Hardness.cycles
