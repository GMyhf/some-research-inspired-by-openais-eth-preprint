import Paper7.DegreeThreePhysicalRelabel
import Paper7.DegreeThreeDegree

/-! Vertex and active-edge renaming preserves actual looplessness,
endpoint uniqueness and total incident degree. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Wired.Relabel
open scoped Classical
variable {L:Type} {A B:Wired L}

theorem loopless (r:Relabel A B) (old:A.G.Loopless):B.G.Loopless:=by
  intro e same
  have eq:=congrArg r.vertex.symm same
  exact old _ ((r.symm.source e).trans (eq.trans (r.symm.target e).symm))

def incidentBackward (r:Relabel A B) (v:B.V):
    B.G.Incident v↪A.G.Incident (r.vertex.symm v) where
  toFun e:=⟨r.edge.symm e.val,by
    rcases e.property with h|h
    · exact .inl ((r.symm.source e.val).trans (congrArg r.vertex.symm h))
    · exact .inr ((r.symm.target e.val).trans (congrArg r.vertex.symm h))⟩
  inj':=by
    intro e f eq
    exact Subtype.ext (r.edge.symm.injective (congrArg Subtype.val eq))

theorem subcubic (r:Relabel A B) (old:A.G.Subcubic):B.G.Subcubic:=by
  intro v
  exact (Finite.card_le_of_embedding (r.incidentBackward v)).trans (old _)

theorem simple (r:Relabel A B)
    (old:Function.Injective (fun e=>(A.G.src e,A.G.dst e))):
    Function.Injective (fun e=>(B.G.src e,B.G.dst e)):=by
  intro e f eq
  apply r.edge.symm.injective
  apply old
  apply Prod.ext
  · exact (r.symm.source e).trans
      ((congrArg r.vertex.symm (congrArg Prod.fst eq)).trans (r.symm.source f).symm)
  · exact (r.symm.target e).trans
      ((congrArg r.vertex.symm (congrArg Prod.snd eq)).trans (r.symm.target f).symm)

end Paper7.DegreeThreeHamiltonian.Wired.Relabel
#print axioms Paper7.DegreeThreeHamiltonian.Wired.Relabel.subcubic
