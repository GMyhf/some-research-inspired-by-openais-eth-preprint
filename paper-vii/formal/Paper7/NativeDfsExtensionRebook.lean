import Paper7.NativeDfsExtensionMeshRun
import Paper7.NativeDfsExtensionRowProof
import Paper7.NativeDfsExtensionLeafRun
/-! A trace is a geometric index for the induction. The actual emitted node
is obtained by appending the new stored packet, and the initial source is
the original graph's ordinary boot file. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History
open NativeDfsActive.Control (Pick)
open Contour
def Layer.book (b:Layer):=b.input.book b.z.node b.geo.hist
def Layer.parent (b:Layer):=rebookParent b.z b.book
def Layer.mesh (b:Layer):Control.Mesh:=
  {b.geo.mesh with parent:=⟨b.parent,b.geo.mesh.parent.ppos,b.geo.mesh.parent.upos⟩}
def Layer.plan (b:Layer):MeshPlan:=⟨b.field,b.mesh,b.capacity⟩
def Layer.stop (b:Layer):Stop:=⟨b.geo.before,b.input,b.sameScale,b.geo.mesh.parent.ppos⟩
def Layer.start (b:Layer):Physical.Begin:=⟨b.field,b.parent⟩
theorem Layer.begins (b:Layer):b.stop.frame.file=b.start.source:=rfl
def Layer.next (b:Layer) (t:b.z.points) (j:Fin (b.q t).N) (a:Pick ((b.q t).visit j)) (g:Fin 64):Stop:=
  ⟨(b.geo.link t j a g).site,b.input,b.sameScale,(b.q t).pos⟩
theorem Layer.child_file (b:Layer) (t:b.z.points) (j:Fin (b.q t).N) (a:Pick ((b.q t).visit j)) (g:Fin 64):
    childSource (((b.plan.q t).visit j).ticket a) g=(b.next t j a g).frame.file:=by
  let z:=(b.geo.link t j a g).z
  have file:=b.input.actual_child z b.geo.hist (b.input.room z b.sameScale)
  apply congrArg (Files.pair b.field.bytes)
  apply congrArg (Files.pair (Files.pair (tally b.z.rootV) (tally b.z.rootE)))
  exact congrArg Node.file file
theorem Layer.child_value (b:Layer) (t:b.z.points) (j:Fin (b.q t).N) (a:Pick ((b.q t).visit j)) (g:Fin 64):
    Leaf.block ((b.plan.q t).visit j).use (b.values t j a g)=(b.next t j a g).file:=rfl
theorem Layer.returned (b:Layer):
    (b.plan.finished (b.plan.p.order.flatMap (b.plan.entries b.values))).problem.output=b.stop.file:=b.answer
end Paper7.NativeDfsExtension
