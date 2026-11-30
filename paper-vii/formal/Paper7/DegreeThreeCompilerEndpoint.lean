import Paper7.DegreeThreeSplitActual
import Paper7.DegreeThreeCompilerStructure
import Paper7.DegreeThreeMatrixArcs
import Paper7.AlgebraPermissionCorePhysical

/-! The complete source-table compiler emits the original endpoint
instance. Its finite arc set is read from the emitted matrix itself. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Compiler.Endpoint
open NativeDfsControl NativeDfsControl.Files MainUniform.Numbers PermissionBridgeOrdinary
open PermissionPathRelabel PermissionRepairVertices
open scoped Classical

theorem positive (p:Input):0<(Compiler.target p).N:=by
  rw [Compiler.vertices]
  omega

def source (p:Input):SplitFile.Input:=PhysicalSplit.input (Compiler.target p) (positive p)
def query (p:Input):ArcQuery:=⟨SplitFile.output (source p),
  finSumFinEquiv (.inl (PhysicalSplit.zero (Compiler.target p) (positive p))),
  Fin.last (Compiler.target p).N⟩

theorem original:Computes Compiler.raw (fun p=>(query p).raw):=by
  have matrix:Computes Compiler.raw (fun p=>(query p).graph.raw):=
    Compiler.graph_file.then_ (SplitFile.original.reindex source)
  have n:N Compiler.raw (fun p=>(Compiler.target p).N):=Compiler.graph_file.first
  exact matrix.both ((const Compiler.raw 0).both n)

theorem distinct (p:Input):(query p).first≠(query p).second:=by
  intro eq
  have h:=congrArg Fin.val eq
  change 0=(Compiler.target p).N at h
  exact (Nat.ne_of_gt (positive p)) h.symm

theorem vertices (p:Input):(query p).graph.n=2*p.n+36*p.m+4:=by
  change (Compiler.target p).N+1= _
  rw [Compiler.vertices]

def models (p:Input) (live:p.T.Live):p.T.Models≃
    Endpoints (fun x y=>(query p).graph.edge x y=true) (query p).first (query p).second:=
  (Compiler.permutations p live).trans (PhysicalSplit.paths (Compiler.target p) (positive p))

theorem arc_set (p:Input):MatrixArcs.arcs (query p).graph=
    (PhysicalSplit.numbered (Compiler.target p) (positive p)).arcs
      (PhysicalSplit.loopless _ _ (Compiler.loopless p)):=
  MatrixArcs.exact_graph _ _ _ (PhysicalSplit.numbered_adjacent _ _)

theorem degree (p:Input):∀v,PermissionPureVertices.degree (MatrixArcs.arcs (query p).graph) v≤3:=by
  rw [arc_set]
  have h:=Graph.original_degree _ (PhysicalSplit.loopless _ (positive p) (Compiler.loopless p))
    (PhysicalSplit.subcubic _ (positive p) (Compiler.subcubic p))
  have di:(fun a b:Fin ((Compiler.target p).N+1)=>Classical.propDecidable (a=b))=
      instDecidableEqFin ((Compiler.target p).N+1):=Subsingleton.elim _ _
  rw [di] at h
  exact h

theorem adjacency (p:Input) (x y:Fin (query p).graph.n):
    banned (MatrixArcs.arcs (query p).graph) x y ↔ (query p).graph.edge x y=true:=by
  rw [arc_set]
  exact (Graph.banned_arcs _ _ x y).trans (PhysicalSplit.numbered_adjacent _ _ x y)

theorem counted (p:Input) (live:p.T.Live):Nat.card p.T.Models=
    PermissionCorePhysical.count (banned (MatrixArcs.arcs (query p).graph)) (query p).first (query p).second:=by
  have eq:banned (MatrixArcs.arcs (query p).graph)=(fun x y=>(query p).graph.edge x y=true):=
    funext (fun x=>funext (fun y=>propext (adjacency p x y)))
  rw [eq]
  exact Nat.card_congr (models p live)

end Paper7.DegreeThreeHamiltonian.Compiler.Endpoint
#print axioms Paper7.DegreeThreeHamiltonian.Compiler.Endpoint.original
#print axioms Paper7.DegreeThreeHamiltonian.Compiler.Endpoint.degree
#print axioms Paper7.DegreeThreeHamiltonian.Compiler.Endpoint.counted
