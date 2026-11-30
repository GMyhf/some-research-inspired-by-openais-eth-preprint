import Paper7.NativeDfsExtensionHermite
import Paper7.NativeDfsExtensionPhases
/-! Completed samples are consumed in their actual order and their physical
Hermite rows join the single parent table. The last instruction reads the
same retained table and emits the complete recovered parent file. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Physical
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsActive
open NativeDfsOrigin.Table
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
structure Point where
  point : MeshPoint
  rest : List point.node.parent.points
  old : Files.Word
def Point.source (r : Point) := Files.pair r.point.profile.bytes
  (Files.pair (Files.pair r.point.node.file r.point.chart.table)
    (Files.pair r.point.node.dimensions (Files.pair (pointStream r.rest) r.old)))
def Point.next (r : Point) : Sweep :=
  ⟨r.point.profile,⟨r.point.node.parent,r.rest,r.old++recordFile r.point.input.records⟩⟩
def Point.event (r : Point) := Event.advance (wrap .mesh r.next.source)
attribute [local irreducible] Prints recordFile MeshPoint.chart MeshPoint.input
theorem Point.action : Prints Point.source (Event.code ∘ Point.event) := by
  let src:=(copy Point.source).second
  let env:=(copy Point.source).first
  have sample:Prints Point.source (MeshPoint.file ∘ Point.point):=env.both src.first
  have new_:=sample.then_ (MeshPoint.collected.reindex Point.point)
  exact advance .mesh (env.both (src.first.first.first.both
    (src.second.second.first.both (src.second.first.both (src.second.second.second.append new_)))))
def endSource (r : NativeDfsExtension.Recovery) := Files.pair r.live.field.bytes
  (Files.pair r.live.node.source (recordFile r.rows))
theorem end_action : Computes endSource (fun r=>(Event.complete r.problem.output).code) := by
  have whole:=copy endSource
  have frame:Prints endSource NativeDfsExtension.Recovery.file:=(whole.first.both whole.second.first).both whole.second.second
  exact NativeDfsActive.Recovery.complete_bit (frame.computes.then_ NativeDfsExtension.Recovery.ordinary)
end Paper7.NativeDfsExtension.Physical
