import Paper7.DegreeThreePlaneAtlasDrawing
import Paper7.DegreeThreePlaneRealizationCounts

/-! The graph drawn here has an edge for each true bit in the public
matrix. Its vertices and its arcs are exactly the ones in the original
Hamiltonian witness predicate. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.MatrixDrawing
open PlaneCross PermissionBridgeOrdinary
variable {n m : ℕ}

def graph (g : GraphFile) : Graph (Fin g.n) (PermanentEncoding.Edge g.edge) :=
  ⟨PermanentEncoding.src g.edge, PermanentEncoding.dst g.edge⟩

def matrix (G : PhysicalGraph) (D : Drawing G.graph) : Drawing (graph G.allowed) := by
  have used (e : PermanentEncoding.Edge G.allowed.edge) :
      ∃ a : G.Active, G.graph.src a = e.val.1 ∧ G.graph.dst a = e.val.2 :=
    (G.matrix_relation _ _).mp e.property
  choose slot left right using used
  have unique : Function.Injective slot := by
    intro e f eq
    apply Subtype.ext
    exact Prod.ext ((left e).symm.trans ((congrArg G.graph.src eq).trans (left f)))
      ((right e).symm.trans ((congrArg G.graph.dst eq).trans (right f)))
  exact D.restrict (Function.Embedding.refl _) ⟨slot, unique⟩ left right

theorem planar (T : ExactTable n m) (live : T.Live) :
    Planar (graph (Numeric.result T).allowed) := by
  obtain ⟨D⟩ := OuterSkeleton.Atlas.planar T live
  let r := (Numeric.crossed T).relabel (Numeric.positive T)
  exact ⟨matrix _ (D.restrict r.symm.vertex.toEmbedding r.symm.edge.toEmbedding
    r.symm.source r.symm.target)⟩

theorem loopless (T : ExactTable n m) (v : Fin (Numeric.result T).N) :
    (Numeric.result T).allowed.edge v v = false := by
  let G := Numeric.result T
  have no := (Numeric.total_degree T).1
  cases h : G.allowed.edge v v with
  | false => rfl
  | true =>
    obtain ⟨e, s, d⟩ := (G.matrix_relation v v).mp h
    exact (no e (s.trans d.symm)).elim

theorem degree (T : ExactTable n m) :
    ∀ v, PermissionPureVertices.degree (MatrixArcs.arcs (Numeric.result T).allowed) v ≤ 3 := by
  let G := Numeric.result T
  have loop := (Numeric.total_degree T).1
  have same := MatrixArcs.exact_graph G.allowed G.graph loop (fun x y => (G.matrix_relation x y).symm)
  rw [same]
  have bound := G.graph.original_degree loop (Numeric.total_degree T).2
  have instances : (fun a b : Fin G.N => Classical.propDecidable (a = b)) = instDecidableEqFin G.N :=
    Subsingleton.elim _ _
  rw [instances] at bound
  exact bound

theorem large (T : ExactTable n m) (hm : 0 < m) : 6 ≤ (Numeric.result T).N := by
  have count := Fintype.card_congr (Numeric.crossed T).vertices
  rw [Fintype.card_fin, Occurrence.size] at count
  change 6 ≤ (Numeric.crossed T).code.n
  omega

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.MatrixDrawing
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.MatrixDrawing.planar
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.MatrixDrawing.degree
