import OriginalEdgeEmission
import Paper7.NativeDfsMeasuredIteration

/-! Native bounded sequential materialization from an actual one-step
continuation and retained original bytes, at the original edge order. -/
namespace Paper7.DiagonalCompose.GeometryRootABI
open NativeDfsActive NativeDfsActive.Direct NativeDfsControl.Files
open NativeDfsControl.Exchange.Controller
open NativePhysicalSlots.File NativeGraphTrial NativeMoment
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def partialEdges (g : OriginalGraph) (j : Nat) : Word :=
  blocks j (edgeRow (endpoints g.x g.y) g.Y g.X)

def loopState (raw : Word) (g : OriginalGraph) (j : Nat) : Word :=
  pair (pair raw (tally j)) (partialEdges g j)

theorem partial_succ (g : OriginalGraph) (j : Nat) :
    partialEdges g (j+1) = partialEdges g j ++
      edgeRow (endpoints g.x g.y) g.Y g.X j := by
  simp [partialEdges, blocks, List.range_succ]

theorem partial_all (g : OriginalGraph) :
    partialEdges g g.E = rawEdges g.x g.y g.Y g.X := rfl

theorem physical_loop (D : Decider) (o : Fin D.k) :
    ∃ Z : Decider, ∃ a : Fin Z.k, ∃ C e : Nat,
    ∀ (raw : Word) (g : OriginalGraph) (L T W : Nat), 0 < g.E →
      (∀ j ≤ g.E, (loopState raw g j).length ≤ L) →
      (∀ j < g.E, ∃ u ≤ T, NativeDfsControl.FileCall.Returns D o
        (Fields.word (false :: loopState raw g j))
        (Fields.word (decide (j+1=g.E) :: loopState raw g (j+1))) u W) →
      let P := C*(L+1)^e
      ∃ u ≤ P+g.E*(116*(L+1)+28*T), NativeDfsControl.FileCall.Returns Z a
        (Fields.word (pair (pair raw []) []))
        (Fields.word (pair (pair raw (tally g.E)) (rawEdges g.x g.y g.Y g.X)))
        u (P+16*W) := by
  obtain ⟨Z,a,C,e,run⟩ := NativeDfsControl.Exchange.Controller.bounded D o
  refine ⟨Z,a,C,e,?_⟩
  intro raw g L T W pos sizes step
  exact run g.E (loopState raw g) L T W pos sizes step

#print axioms partial_succ
#print axioms partial_all
#print axioms physical_loop
end Paper7.DiagonalCompose.GeometryRootABI
