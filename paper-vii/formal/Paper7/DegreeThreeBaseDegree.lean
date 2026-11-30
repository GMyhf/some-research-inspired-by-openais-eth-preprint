import Paper7.DegreeThreeDegree
import Paper7.DegreeThreeBasePorts

/-! The initial ring and its disjoint alternative endpoints have
total incident degree at most three at every literal vertex. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Base
open Equiv
open scoped Classical
variable {n m:ℕ}

def incidentChoice (v:Vertex n m):Edge n m:=
  if h:∃e:Extra n m,extraSource e=v ∨ extraTarget e=v then .inr (Classical.choose h) else .inl v
def incidentList (v:Vertex n m):Fin 3→Edge n m:=
  ![.inl v,.inl ((next (fun _=>0)).symm v),incidentChoice v]

theorem incident_cover (v:Vertex n m) (e:Edge n m)
    (h:(graph n m).src e=v ∨ (graph n m).dst e=v):∃i:Fin 3,incidentList v i=e:=by
  rcases e with w|e
  · rcases h with h|h
    · exact ⟨0,congrArg Sum.inl h.symm⟩
    · refine ⟨1,congrArg Sum.inl ?_⟩
      exact ((next (fun _=>0)).symm_apply_eq).mpr h.symm
  · have has:∃f:Extra n m,extraSource f=v ∨ extraTarget f=v:=⟨e,h⟩
    refine ⟨2,?_⟩
    change incidentChoice v=Sum.inr e
    rw [incidentChoice,dif_pos has]
    apply congrArg Sum.inr
    exact extra_incident_unique v _ e (Classical.choose_spec has) h

theorem subcubic:(graph n m).Subcubic:=fun v=>
  Graph.degree_cover _ v (incidentList v) (incident_cover v)

end Paper7.DegreeThreeHamiltonian.Base

namespace Paper7.DegreeThreeHamiltonian.Wired
variable {L:Type}
theorem compile_loopless (W:Wired L) (ps:List (Pair L)) (h:W.G.Loopless):
    (W.compile ps).G.Loopless:=by
  induction ps generalizing W with
  | nil=>exact h
  | cons p ps ih=>exact ih (W.step p) (XorGraph.loopless W.G _ _ h)

theorem compile_subcubic (W:Wired L) (ps:List (Pair L)) (h:W.G.Loopless) (d:W.G.Subcubic):
    (W.compile ps).G.Subcubic:=by
  induction ps generalizing W with
  | nil=>exact d
  | cons p ps ih=>
    apply ih (W.step p) (XorGraph.loopless W.G _ _ h)
    exact XorGraph.subcubic W.G _ _ h (fun eq=>p.property (W.signal.injective eq)) d

end Paper7.DegreeThreeHamiltonian.Wired
#print axioms Paper7.DegreeThreeHamiltonian.Base.subcubic
#print axioms Paper7.DegreeThreeHamiltonian.Wired.compile_subcubic
