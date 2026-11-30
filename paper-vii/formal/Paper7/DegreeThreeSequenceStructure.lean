import Paper7.DegreeThreePhysicalSequence
import Paper7.DegreeThreeRelabelDegree
import Paper7.DegreeThreePendingSimple

/-! Structural guarantees of the actual stable-slot graph updates.
Inactive slots never count as graph edges or vertex incidences. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PhysicalGraph
open scoped Classical

theorem sequence_loopless (G:PhysicalGraph) (h:G.Sound) (ps:List (Wired.Pair (Fin G.L)))
    (old:G.graph.Loopless):(G.sequence h ps).graph.Loopless:=by
  cases ps with
  | nil=>rw [sequence];exact old
  | cons p ps=>
    rw [sequence]
    apply sequence_loopless (G.stepJob h p).update ((G.stepJob h p).sound h) ps
    exact ((G.stepJob h p).represents h).loopless (XorGraph.loopless _ _ _ old)
termination_by ps.length

theorem sequence_subcubic (G:PhysicalGraph) (h:G.Sound) (ps:List (Wired.Pair (Fin G.L)))
    (loop:G.graph.Loopless) (old:G.graph.Subcubic):(G.sequence h ps).graph.Subcubic:=by
  cases ps with
  | nil=>rw [sequence];exact old
  | cons p ps=>
    rw [sequence]
    apply sequence_subcubic (G.stepJob h p).update ((G.stepJob h p).sound h) ps
    · exact ((G.stepJob h p).represents h).loopless (XorGraph.loopless _ _ _ loop)
    · apply ((G.stepJob h p).represents h).subcubic
      exact XorGraph.subcubic _ _ _ loop (fun eq=>p.property (h.1 (congrArg Subtype.val eq))) old
termination_by ps.length

theorem sequence_simple (G:PhysicalGraph) (h:G.Sound) (ps:List (Wired.Pair (Fin G.L)))
    (old:(G.wired h).PendingSimple ps):
    Function.Injective (fun e=>((G.sequence h ps).graph.src e,(G.sequence h ps).graph.dst e)):=by
  cases ps with
  | nil=>
    rw [sequence]
    exact (G.wired h).pending_empty old
  | cons p ps=>
    rw [sequence]
    apply sequence_simple (G.stepJob h p).update ((G.stepJob h p).sound h) ps
    apply ((G.stepJob h p).represents h).pending ps
    exact (G.wired h).step_pending p ps old
termination_by ps.length

end Paper7.DegreeThreeHamiltonian.PhysicalGraph
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.sequence_subcubic
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.sequence_simple
