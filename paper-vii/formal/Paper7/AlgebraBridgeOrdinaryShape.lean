import Paper7.AlgebraBridgeOrdinaryNodeFacts

/-! The original graph-only promise survives the actual compact
child numbering. On this promise, the physical node instruction can
never return an unknown leaf without issuing a genuine split. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open PermissionBridgeLayout

def Endpoint.Structured (p:Endpoint):Prop:=
  ∃level:Fin p.query.graph.n→ℕ,Shape p.query.graph.edge level

theorem Selection.shape (p:Selection) (level:Fin p.graph.n→ℕ) (law:Shape p.graph.edge level):
    Shape p.child.edge (level∘Subset.number p.mask.members):=
  PermissionBridgeLayout.inherit p.graph.edge level law (Subset.number p.mask.members).toEmbedding

theorem Endpoint.fork_structured (p l r:Endpoint) (yes:p.inspect=.fork l r) (law:p.Structured):
    l.Structured ∧ r.Structured:=by
  obtain ⟨q,hp,hl,hr,_,_⟩:=p.fork_source l r yes
  subst p l r
  obtain ⟨level,law⟩:=law
  exact ⟨⟨_,q.leftSelection.shape level law⟩,⟨_,q.rightSelection.shape level law⟩⟩

theorem Endpoint.unknown_unstructured (p:Endpoint) (yes:p.inspect=.finish none):¬p.Structured:=by
  rintro ⟨level,law⟩
  apply p.inspect_cases (fun a=>a=.finish none→False) ?_ ?_ ?_ yes
  · intro _ _ eq;cases eq
  · intro empty absent
    obtain ⟨e,found⟩:=PermissionBridgeDetection.witness p.query.graph.edge level law
      p.query.first p.query.second empty
    rw [absent] at found
    cases found
  · intro q _ _ eq
    unfold Found.branch at eq
    split at eq
    · cases eq
    · split at eq <;>cases eq

end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.Endpoint.fork_structured
#print axioms Paper7.PermissionBridgeOrdinary.Endpoint.unknown_unstructured
