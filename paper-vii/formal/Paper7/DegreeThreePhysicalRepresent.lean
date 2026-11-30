import Paper7.DegreeThreePhysicalSlots
import Paper7.DegreeThreePhysicalRelabel

/-! Record-valued correspondence usable at each actual replacement.
Its induced tour equivalence is compatible with every subsequent
exclusive-or constraint list on the same original public labels. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job
open scoped Classical
def pair_ (p:Job):Wired.Pair (Fin p.G.L):=⟨(p.u,p.v),fun eq=>p.distinct (congrArg p.G.signal eq)⟩
def represents (p:Job) (h:p.G.Sound):
    Wired.Relabel ((p.G.wired h).step p.pair_) (p.update.wired (p.sound h)) where
  vertex:=finSumFinEquiv
  edge:=p.edgeEquiv h
  source:=p.source_slot h
  target:=p.target_slot h
  signal l:=Subtype.ext (p.signal_slot h l)

def whole_stage (p:Job) (h:p.G.Sound) (next:List (Wired.Pair (Fin p.G.L))):
    (p.G.wired h).Solutions (p.pair_::next)≃(p.update.wired (p.sound h)).Solutions next:=
  ((p.G.wired h).first p.pair_ next).trans ((p.represents h).solutions next)

theorem preserves_labels (p:Job) (h:p.G.Sound) (next:List (Wired.Pair (Fin p.G.L)))
    (t:(p.G.wired h).Solutions (p.pair_::next)) (l:Fin p.G.L):
    ((p.whole_stage h next t).val).Uses ((p.update.wired (p.sound h)).signal l) ↔ t.val.Uses ((p.G.wired h).signal l):=
  ((p.represents h).mark _ l).trans ((p.G.wired h).first_signal p.pair_ next t l)
end Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job.represents
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job.whole_stage
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job.preserves_labels
