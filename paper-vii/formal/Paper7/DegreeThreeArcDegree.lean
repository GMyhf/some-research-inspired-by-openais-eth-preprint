import Paper7.DegreeThreeDegree
import Paper7.AlgebraPermissionPureVertices

/-! Convert actual loopless named edges to the original finite arc set.
The original total incident degree is bounded by the named-edge degree. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Graph
open PermissionSecretTour Finset
open scoped Classical
variable {V E:Type} [Fintype E]

def adjacent (G:Graph V E) (x y:V):Prop:=∃e,G.src e=x ∧ G.dst e=y
def arc (G:Graph V E) (loop:G.Loopless) (e:E):Arc V:=⟨(G.src e,G.dst e),loop e⟩
def arcs (G:Graph V E) (loop:G.Loopless):Finset (Arc V):=univ.image (G.arc loop)

theorem mem_arcs (G:Graph V E) (loop:G.Loopless) (a:Arc V):
    a∈G.arcs loop ↔ G.adjacent a.val.1 a.val.2:=by
  simp only [arcs,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨e,eq⟩
    exact ⟨e,congrArg (fun z:Arc V=>z.val.1) eq,congrArg (fun z:Arc V=>z.val.2) eq⟩
  · rintro ⟨e,hs,hd⟩
    exact ⟨e,Subtype.ext (Prod.ext hs hd)⟩

theorem incident_image (G:Graph V E) (loop:G.Loopless) (v:V):
    (G.arcs loop).filter (fun e=>e.val.1=v ∨ e.val.2=v)=
      (univ.filter (fun e=>G.src e=v ∨ G.dst e=v)).image (G.arc loop):=by
  ext a
  constructor
  · intro h
    obtain ⟨e,_,eq⟩:=mem_image.mp (mem_filter.mp h).1
    refine mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
    have h':=(mem_filter.mp h).2
    rw [←eq] at h'
    exact h'
  · rintro h
    obtain ⟨e,he,rfl⟩:=mem_image.mp h
    exact mem_filter.mpr ⟨mem_image.mpr ⟨e,mem_univ _,rfl⟩,(mem_filter.mp he).2⟩

theorem arc_degree (G:Graph V E) (loop:G.Loopless) (v:V):
    PermissionPureVertices.degree (G.arcs loop) v≤G.Degree v:=by
  rw [PermissionPureVertices.counts,G.incident_image loop v]
  apply (card_image_le).trans_eq
  change (univ.filter (fun e=>G.src e=v ∨ G.dst e=v)).card=Nat.card {e:E//G.src e=v ∨ G.dst e=v}
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem original_degree (G:Graph V E) (loop:G.Loopless) (h:G.Subcubic):
    ∀v,PermissionPureVertices.degree (G.arcs loop) v≤3:=fun v=>(G.arc_degree loop v).trans (h v)

end Paper7.DegreeThreeHamiltonian.Graph
#print axioms Paper7.DegreeThreeHamiltonian.Graph.original_degree
