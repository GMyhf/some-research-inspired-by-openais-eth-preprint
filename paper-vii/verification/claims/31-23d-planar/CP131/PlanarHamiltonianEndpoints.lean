import CP131.ForcedClosingArc
import Paper7.DegreeThreeRegularComplete

/-! The regular planar matrix already contains a vertex with exactly one
incoming arc. Print that vertex and its unique predecessor as the start
and finish of the endpoint query on the very same matrix. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint

open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeValueOracle
open NativeDfsControl NativeDfsControl.Files MainUniform.Numbers
open PermissionBridgeOrdinary PermissionRepairVertices PermissionPathRelabel
open PlaneDrawing PlaneDrawing.MatrixDrawing
open scoped Classical

def query (p : Compiler.Input) : ArcQuery :=
  ⟨Regular.Matrix.output p, Fin.last (Regular.Matrix.old p).n,
    (Regular.Matrix.specified p 1).castSucc⟩

theorem distinct (p : Compiler.Input) : (query p).first ≠ (query p).second := by
  intro eq
  exact (Nat.ne_of_gt (Regular.Matrix.small p 1)) (congrArg Fin.val eq)

theorem incoming (p : Compiler.Input) (v : Fin (query p).graph.n) :
    (query p).graph.edge v (query p).first = true ↔ v = (query p).second := by
  refine Fin.lastCases (motive := fun u =>
    (Regular.Matrix.output p).edge u (Fin.last (Regular.Matrix.old p).n) = true ↔
      u = (Regular.Matrix.specified p 1).castSucc) ?_ (fun u => ?_) v
  · change (Regular.Matrix.output p).edge (Fin.last _) (Fin.last _) = true ↔
      Fin.last _ = (Regular.Matrix.specified p 1).castSucc
    rw [Regular.Matrix.last_last]
    exact iff_of_false (by decide) (distinct p)
  · change (Regular.Matrix.output p).edge u.castSucc (Fin.last _) = true ↔
      u.castSucc = (Regular.Matrix.specified p 1).castSucc
    rw [Regular.Matrix.old_last, decide_eq_true_eq]
    constructor
    · intro h
      exact congrArg Fin.castSucc (Fin.ext h : u = Regular.Matrix.specified p 1)
    · exact fun h => congrArg Fin.val h

theorem physical : Computes Compiler.raw (fun p => (query p).raw) := by
  have src : Computes Compiler.raw Compiler.raw := (copy Compiler.raw).computes
  have n : N Compiler.raw (fun p => p.n) := src.first
  have m : N Compiler.raw (fun p => p.m) := src.second.first
  have apex : N Compiler.raw (fun p => (Regular.Matrix.old p).n) :=
    PlaneCross.Address.original.first
  have connector : N Compiler.raw (fun p => Regular.Matrix.name p 1) :=
    plus (mul n (const Compiler.raw 2))
      (plus (mul m (const Compiler.raw 12)) (const Compiler.raw 1))
  exact Regular.Matrix.physical.both (apex.both connector)

theorem raw_length (q : ArcQuery) :
    q.raw.length = 2 * (2 * q.graph.n + q.graph.n * q.graph.n + 1) +
      (2 * q.first.val + q.second.val + 1) + 1 := by
  simp only [ArcQuery.raw, NativeDfsLeaf.Product.pair_size, GraphFile.size,
    tally, List.length_replicate]

theorem enabled_iff (g : GraphFile) (loopless : ∀ v, g.edge v v = false)
    (x y : Fin g.n) : banned (MatrixArcs.arcs g) x y ↔ g.edge x y = true := by
  constructor
  · rintro ⟨a, ha, pair_eq⟩
    have h := (MatrixArcs.mem_arcs g a).mp ha
    rwa [pair_eq] at h
  · intro h
    have ne : x ≠ y := by
      rintro rfl
      rw [loopless x] at h
      contradiction
    let a : PermissionSecretTour.Arc (Fin g.n) := ⟨(x, y), ne⟩
    exact ⟨a, (MatrixArcs.mem_arcs g a).mpr h, rfl⟩

abbrev Paths (q : ArcQuery) :=
  Endpoints (banned (MatrixArcs.arcs q.graph)) q.first q.second

abbrev endpointCount (q : ArcQuery) :=
  PermissionCorePhysical.count (banned (MatrixArcs.arcs q.graph)) q.first q.second

def cyclesPaths (p : Compiler.Input) (loopless : ∀ v, (query p).graph.edge v v = false) :
    (Regular.Matrix.host p).Cycles ≃ Paths (query p) := by
  have cells : banned (MatrixArcs.arcs (query p).graph) =
      (fun x y => (query p).graph.edge x y = true) :=
    funext fun x => funext fun y => propext (enabled_iff _ loopless x y)
  unfold Paths
  rw [cells]
  exact (GlobalParityHamiltonianHard.selections (query p).graph.edge).trans
    (CP131.ForcedClosingArc.equiv
      (fun x y : Fin (query p).graph.n => (query p).graph.edge x y = true)
      (query p).first (query p).second (incoming p))

structure Shape (q : ArcQuery) : Prop where
  distinct : q.first ≠ q.second
  large : 6 ≤ q.graph.n
  loopless : ∀ v, q.graph.edge v v = false
  degrees : ∀ v, PermissionPureVertices.degree (MatrixArcs.arcs q.graph) v = 3 ∧
    Nat.card (Regular.Out (graph q.graph) v) ≤ 2 ∧ Nat.card (Regular.In_ (graph q.graph) v) ≤ 2
  planar : Planar (graph q.graph)

theorem table (p : Compiler.Input) (live : p.T.Live) (row : 0 < p.m) :
    Shape (query p) ∧ Nonempty (p.T.Models ≃ Paths (query p)) := by
  obtain ⟨⟨large, loopless, degrees, planar⟩, ⟨models⟩⟩ :=
    Regular.Matrix.original_table p live row
  exact ⟨⟨distinct p, large, loopless, degrees, planar⟩,
    ⟨models.trans (cyclesPaths p loopless)⟩⟩

theorem table_count (p : Compiler.Input) (live : p.T.Live) (row : 0 < p.m) :
    endpointCount (query p) = Nat.card p.T.Models := by
  obtain ⟨_, ⟨e⟩⟩ := table p live row
  exact (Nat.card_congr e).symm

theorem parsimonious {f : Input → ℕ} (hf : SharpP f) :
    ∃ a : Input → ArcQuery, Prints Fields.bits (fun x => (a x).raw) ∧
      ∀ x, Shape (a x) ∧ endpointCount (a x) = f x := by
  obtain ⟨D, k, d, computes⟩ := hf
  let source := ExactVerifier.target D k d
  refine ⟨fun x => query (source x),
    (ExactVerifier.original D k d).then_ ((Capped.totalize physical).reindex source), ?_⟩
  intro x
  have live := ExactVerifier.live D k d x
  have row := Regular.Matrix.rows D k d x
  exact ⟨(table (source x) live row).1, (table_count (source x) live row).trans
    ((ExactVerifier.counted D k d x).trans (computes x).symm)⟩

end Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint

#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.query
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.distinct
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.incoming
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.physical
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.raw_length
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.enabled_iff
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Paths
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.endpointCount
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.cyclesPaths
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Shape
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.table
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.table_count
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.parsimonious
