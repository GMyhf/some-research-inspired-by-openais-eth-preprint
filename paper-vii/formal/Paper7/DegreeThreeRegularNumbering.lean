import Paper7.DegreeThreeRegularFan
import Paper7.DegreeThreePlaneMatrixDrawing

/-! Relate an arbitrary numbered simple graph to the actual true
Boolean matrix cells, with the induced cycle, incidence and drawing
maps. The numbering is fixed independently of a tour or a weight. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular
open PlaneDrawing PlaneDrawing.MatrixDrawing PermissionBridgeOrdinary
open scoped Classical BigOperators
variable {V E:Type} {G:Graph V E} {g:GraphFile}
structure Numbering (G:Graph V E) (g:GraphFile) where
  num:V≃Fin g.n
  cells:∀x y,g.edge (num x) (num y)=true↔G.adjacent x y
namespace Numbering
variable (M:Numbering G g)
def cycles: G.Supported≃GlobalParityHamiltonianHard.Supported g.edge:=
  Equiv.subtypeEquiv M.num.permCongr (fun f=>by
    constructor
    · rintro ⟨span,allow⟩
      refine ⟨GlobalParitySortedCycle.relabel _ _ span,?_⟩
      intro y;obtain ⟨x,rfl⟩:=M.num.surjective y
      rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
      exact (M.cells x (f x)).mpr (allow x)
    · rintro ⟨span,allow⟩
      have old:=GlobalParitySortedCycle.relabel M.num.symm _ span
      rw [←Equiv.permCongr_symm,Equiv.symm_apply_apply] at old
      refine ⟨old,?_⟩;intro x
      have h:=allow (M.num x);rw [Equiv.permCongr_apply,Equiv.symm_apply_apply] at h
      exact (M.cells x (f x)).mp h)
def selections: G.Supported≃HamiltonianWitness.CycleSet (PermanentEncoding.src g.edge) (PermanentEncoding.dst g.edge):=
  M.cycles.trans (GlobalParityHamiltonianHard.selections _).symm
def edges (simple:Function.Injective (fun e=>(G.src e,G.dst e))):E≃PermanentEncoding.Edge g.edge:=by
  let f:=fun e:E=>(⟨(M.num (G.src e),M.num (G.dst e)),(M.cells _ _).mpr ⟨e,rfl,rfl⟩⟩:PermanentEncoding.Edge g.edge)
  apply Equiv.ofBijective f
  constructor
  · intro e h hit;apply simple;exact Prod.ext (M.num.injective (congrArg (fun z:PermanentEncoding.Edge g.edge=>z.val.1) hit))
      (M.num.injective (congrArg (fun z:PermanentEncoding.Edge g.edge=>z.val.2) hit))
  · rintro ⟨⟨u,v⟩,h⟩;obtain ⟨x,rfl⟩:=M.num.surjective u;obtain ⟨y,rfl⟩:=M.num.surjective v
    obtain ⟨e,he,hd⟩:=(M.cells x y).mp h
    exact ⟨e,Subtype.ext (Prod.ext (congrArg M.num he) (congrArg M.num hd))⟩
variable (simple:Function.Injective (fun e=>(G.src e,G.dst e)))
theorem left (e:PermanentEncoding.Edge g.edge):G.src ((M.edges simple).symm e)=M.num.symm ((graph g).src e):=by
  apply M.num.injective;rw [Equiv.apply_symm_apply]
  exact congrArg (fun z:PermanentEncoding.Edge g.edge=>z.val.1) ((M.edges simple).apply_symm_apply e)
theorem right (e:PermanentEncoding.Edge g.edge):G.dst ((M.edges simple).symm e)=M.num.symm ((graph g).dst e):=by
  apply M.num.injective;rw [Equiv.apply_symm_apply]
  exact congrArg (fun z:PermanentEncoding.Edge g.edge=>z.val.2) ((M.edges simple).apply_symm_apply e)
def drawing (D:Drawing G):Drawing (graph g):=D.restrict M.num.symm.toEmbedding (M.edges simple).symm.toEmbedding (M.left simple) (M.right simple)
def incidence (v:V):G.Incident v≃(graph g).Incident (M.num v):=
  (M.edges simple).subtypeEquiv (fun e=>by
    change (G.src e=v ∨ G.dst e=v)↔(M.num (G.src e)=M.num v ∨ M.num (G.dst e)=M.num v)
    simp only [M.num.injective.eq_iff])
include M simple in
theorem degree (regular:∀v,G.Degree v=3):∀v,(graph g).Degree v=3:=by
  intro v;obtain ⟨w,rfl⟩:=M.num.surjective v
  exact (Nat.card_congr (M.incidence simple w)).symm.trans (regular w)
include M simple in
theorem through (both:∀v,Through G v):∀v,Through (graph g) v:=by
  intro v;obtain ⟨w,rfl⟩:=M.num.surjective v;obtain ⟨⟨e,eq⟩,⟨f,feq⟩⟩:=both w
  exact ⟨⟨M.edges simple e,congrArg M.num eq⟩,⟨M.edges simple f,congrArg M.num feq⟩⟩
include M in
theorem no_loop (loop:G.Loopless) (v:Fin g.n):g.edge v v=false:=by
  obtain ⟨w,rfl⟩:=M.num.surjective v
  cases h:g.edge (M.num w) (M.num w) with
  | false=>rfl
  | true=>obtain ⟨e,he,hd⟩:=(M.cells w w).mp h;exact (loop e (he.trans hd.symm)).elim
include M in
theorem graph_loopless (loop:G.Loopless):(graph g).Loopless:=by
  rintro ⟨⟨u,v⟩,h⟩ eq;change u=v at eq;subst v
  change g.edge u u=true at h;rw [M.no_loop loop] at h;cases h
theorem matrix_adjacent (g:GraphFile) (u v:Fin g.n):(graph g).adjacent u v↔g.edge u v=true:=by
  constructor
  · rintro ⟨⟨⟨x,y⟩,h⟩,rfl,rfl⟩;exact h
  · intro h;exact ⟨⟨(u,v),h⟩,rfl,rfl⟩
theorem named_degree {A B:Type} [Fintype B] (H:Graph A B) (loop:H.Loopless)
    (inj:Function.Injective (H.arc loop)) (v:A):
    PermissionPureVertices.degree (H.arcs loop) v=H.Degree v:=by
  rw [PermissionPureVertices.counts,H.incident_image loop v,Finset.card_image_of_injective _ inj]
  change (Finset.univ.filter (fun e=>H.src e=v ∨ H.dst e=v)).card=Nat.card {e:_//H.src e=v ∨ H.dst e=v}
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
theorem true_degree (g:GraphFile) (loop:(graph g).Loopless) (v:Fin g.n):
    PermissionPureVertices.degree (MatrixArcs.arcs g) v=(graph g).Degree v:=by
  let H:=graph g
  have arcs:=MatrixArcs.exact_graph g H loop (matrix_adjacent g)
  have inj:Function.Injective (H.arc loop):=by
    intro e f eq;apply Subtype.ext
    exact congrArg (fun a:PermissionSecretTour.Arc (Fin g.n)=>a.val) eq
  have same:=named_degree H loop inj v
  have instances:(fun a b:Fin g.n=>Classical.propDecidable (a=b))=instDecidableEqFin g.n:=Subsingleton.elim _ _
  rw [instances] at same;rw [arcs];exact same
end Numbering
end Paper7.DegreeThreeHamiltonian.Regular
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Numbering.selections
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Numbering.true_degree
