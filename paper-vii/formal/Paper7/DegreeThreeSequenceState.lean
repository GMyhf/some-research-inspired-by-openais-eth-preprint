import Paper7.DegreeThreePhysicalSequence

/-! The actual iterative state consists only of the current physical
graph and the remaining explicitly encoded signal pairs. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Sequence
open NativeDfsControl NativeDfsControl.Files

def requests {l:ℕ}:List (Wired.Pair (Fin l))→Word
  | []=>[]
  | p::ps=>pair (pair (tally p.val.1.val) (tally p.val.2.val)) (requests ps)

structure State where
  G:PhysicalGraph
  sound:G.Sound
  pending:List (Wired.Pair (Fin G.L))

namespace State
def raw (p:State):Word:=pair p.G.raw (requests p.pending)
def advance (p:State):State:=match p.pending with
  | []=>p
  | q::qs=>⟨(p.G.stepJob p.sound q).update,(p.G.stepJob p.sound q).sound p.sound,qs⟩

def run (p:State):ℕ→State
  | 0=>p
  | k+1=>advance (run p k)

theorem advance_sizes (p:State):
    (advance p).G.N≤p.G.N+8 ∧ (advance p).G.M≤p.G.M+14 ∧ (advance p).G.L=p.G.L ∧
      (advance p).pending.length=p.pending.length-1:=by
  cases p with
  | mk G sound ps=>cases ps <;>simp [advance,PhysicalGraph.stepJob,PhysicalGraph.Job.update]

theorem run_sizes (p:State) (k:ℕ):
    (run p k).G.N≤p.G.N+8*k ∧ (run p k).G.M≤p.G.M+14*k ∧ (run p k).G.L=p.G.L ∧
      (run p k).pending.length=p.pending.length-k:=by
  induction k with
  | zero=>simp [run]
  | succ k ih=>
    have h:=advance_sizes (run p k)
    change (advance (run p k)).G.N≤ _ ∧ (advance (run p k)).G.M≤ _ ∧
      (advance (run p k)).G.L= _ ∧ (advance (run p k)).pending.length= _
    omega

def result (p:State):PhysicalGraph:=p.G.sequence p.sound p.pending

theorem advance_result (p:State):result (advance p)=result p:=by
  cases p with
  | mk G h ps=>
    cases ps with
    | nil=>rfl
    | cons q qs=>
      change (G.stepJob h q).update.sequence _ qs=G.sequence h (q::qs)
      rw [PhysicalGraph.sequence]

theorem run_result (p:State) (k:ℕ):result (run p k)=result p:=by
  induction k with
  | zero=>rfl
  | succ k ih=>exact (advance_result (run p k)).trans ih

theorem finished (p:State):
    (run p (p.pending.length+1)).pending=[] ∧ (run p (p.pending.length+1)).G=result p:=by
  have empty_:(run p (p.pending.length+1)).pending=[]:=
    List.length_eq_zero_iff.mp (by have h:=(run_sizes p (p.pending.length+1)).2.2.2;omega)
  refine ⟨empty_,?_⟩
  have h:=run_result p (p.pending.length+1)
  unfold result at h
  rw [empty_,PhysicalGraph.sequence] at h
  exact h

end State
end Paper7.DegreeThreeHamiltonian.Sequence
#print axioms Paper7.DegreeThreeHamiltonian.Sequence.State.finished
