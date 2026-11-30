import Paper7.DegreeThreePlaneAddressOriginal
import Paper7.DegreeThreeOriginalHardness

/-! One ordinary printer computes the complete matrix of the actual routed
cycle instance for any original #P verifier. Splitting its selected vertex
also yields the corresponding parsimonious endpoint instance. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
open PhysicalSplit PlaneCross Numeric
open NativeDfsControl NativeDfsControl.Files NativeValueOracle CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open PermissionBridgeOrdinary PermissionRepairVertices PermissionPathRelabel
open scoped Classical

theorem cycles {f:Input→ℕ} (hf:SharpP f):
    ∃a:Input→Compiler.Input,Prints Fields.bits (fun x=>(Numeric.result (a x).T).allowed.raw) ∧
      ∀x,(a x).T.Live ∧ (Numeric.result (a x).T).graph.Loopless ∧ (Numeric.result (a x).T).graph.Subcubic ∧
        Nat.card (HamiltonianWitness.CycleSet
          (PermanentEncoding.src (Numeric.result (a x).T).allowed.edge)
          (PermanentEncoding.dst (Numeric.result (a x).T).allowed.edge))=f x:=by
  obtain ⟨a,file,semantic⟩:=ExactVerifier.hardness hf
  refine ⟨a,file.then_ ((Capped.totalize Address.original).reindex a),?_⟩
  intro x
  exact ⟨(semantic x).1,(Numeric.total_degree _).1,(Numeric.total_degree _).2,
    (Nat.card_congr (Numeric.models _ (semantic x).1)).symm.trans (semantic x).2⟩

namespace Endpoint
def graph (p:Compiler.Input):PhysicalGraph:=Numeric.result p.T
theorem positive (p:Compiler.Input):0<(graph p).N:=Numeric.positive p.T
def source (p:Compiler.Input):SplitFile.Input:=PhysicalSplit.input (graph p) (positive p)
def query (p:Compiler.Input):ArcQuery:=⟨SplitFile.output (source p),finSumFinEquiv (.inl (PhysicalSplit.zero (graph p) (positive p))),Fin.last (graph p).N⟩
theorem original:Computes Compiler.raw (fun p=>(query p).raw):=by
  have m:Computes Compiler.raw (fun p=>(query p).graph.raw):=Address.original.then_ (SplitFile.original.reindex source)
  have n:MainUniform.Numbers.N Compiler.raw (fun p=>(graph p).N):=Address.original.first
  exact m.both ((MainUniform.Numbers.const Compiler.raw 0).both n)
theorem distinct (p:Compiler.Input):(query p).first≠(query p).second:=by
  intro eq
  exact Nat.ne_of_gt (positive p) (congrArg Fin.val eq).symm
theorem degree (p:Compiler.Input):∀v,PermissionPureVertices.degree (MatrixArcs.arcs (query p).graph) v≤3:=by
  have arcs:MatrixArcs.arcs (query p).graph=(PhysicalSplit.numbered (graph p) (positive p)).arcs
      (PhysicalSplit.loopless (graph p) (positive p) (Numeric.total_degree p.T).1):=
    MatrixArcs.exact_graph _ _ _ (PhysicalSplit.numbered_adjacent (graph p) (positive p))
  rw [arcs]
  have h:=Graph.original_degree _ (PhysicalSplit.loopless (graph p) (positive p) (Numeric.total_degree p.T).1)
    (PhysicalSplit.subcubic (graph p) (positive p) (Numeric.total_degree p.T).2)
  have d:(fun a b:Fin ((graph p).N+1)=>Classical.propDecidable (a=b))=instDecidableEqFin _:=Subsingleton.elim _ _
  rw [d] at h;exact h
theorem counted (p:Compiler.Input) (live:p.T.Live):Nat.card p.T.Models=
    PermissionCorePhysical.count (banned (MatrixArcs.arcs (query p).graph)) (query p).first (query p).second:=by
  have arcs:MatrixArcs.arcs (query p).graph=(PhysicalSplit.numbered (graph p) (positive p)).arcs
      (PhysicalSplit.loopless (graph p) (positive p) (Numeric.total_degree p.T).1):=
    MatrixArcs.exact_graph _ _ _ (PhysicalSplit.numbered_adjacent (graph p) (positive p))
  have adj:banned (MatrixArcs.arcs (query p).graph)=(fun x y=>(query p).graph.edge x y=true):=by
    funext x y;apply propext;rw [arcs]
    exact (Graph.banned_arcs _ _ _ _).trans (PhysicalSplit.numbered_adjacent _ _ _ _)
  rw [adj]
  exact Nat.card_congr (((Numeric.models p.T live).trans (graph p).edgeSelections.symm).trans (PhysicalSplit.paths (graph p) (positive p)))
theorem from_verifier {f:Input→ℕ} (hf:SharpP f):∃a:Input→ArcQuery,Prints Fields.bits (fun x=>(a x).raw) ∧
    ∀x,(a x).first≠(a x).second ∧ (∀v,PermissionPureVertices.degree (MatrixArcs.arcs (a x).graph) v≤3) ∧
      PermissionCorePhysical.count (banned (MatrixArcs.arcs (a x).graph)) (a x).first (a x).second=f x:=by
  obtain ⟨a,src,semantic⟩:=ExactVerifier.hardness hf
  refine ⟨query∘a,src.then_ ((Capped.totalize original).reindex a),?_⟩
  intro x;exact ⟨distinct _,degree _,(counted _ (semantic x).1).symm.trans (semantic x).2⟩
end Endpoint
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.cycles
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.Endpoint.from_verifier

