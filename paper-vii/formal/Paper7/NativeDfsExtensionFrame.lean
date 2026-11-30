import Paper7.NativeDfsExtensionHistory
import Paper7.NativeDfsExtensionLeafRoot
import Paper7.NativeDfsRootedLeaf

/-! The graph and the creation directory keep the original compact encoding.
The work field is the whole selected power basis, at the current node's
precision. Reading an original or posted entry uses its genuine archive. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf.OwnerFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints

structure Frame where
  field : BinaryProfile
  rooted : Rooted
  positive : 0<rooted.node.p

def Frame.file (a : Frame) := Files.pair a.field.bytes a.rooted.source
def Frame.working (a : Frame) : Use := ⟨a.field,a.rooted.node.p,a.positive⟩
def Frame.work (a : Frame) := Files.pair (tally a.rooted.node.p) (Files.pair (tally 1) (tally a.field.e))
def Frame.medium (a : Frame) := Files.pair a.work (Files.pair (tally a.rooted.node.B) a.rooted.node.book)
def Frame.graph (a : Frame) : Geometry := {a.rooted.geom with archive:=a.medium}
def Frame.job (a : Frame) := Leaf.Bare.graphSource a.graph a.working

theorem Frame.row (i : Fin 9) : Prints Frame.file (fun a=>tally (a.rooted.node.fields i)) :=
  (copy Frame.file).second.then_ ((Rooted.field i).reindex Frame.rooted)
theorem Frame.basis : Prints Frame.file (fun a=>tally a.field.e) :=
  (copy Frame.file).first.length_.congr (fun _=>by simp)
theorem Frame.archive : Prints Frame.file Frame.medium := by
  have work_ : Prints Frame.file Frame.work := (Frame.row 6).both ((constant _ (tally 1)).both Frame.basis)
  exact work_.both ((Frame.row 8).both (copy Frame.file).second.second.second.second.second)
theorem Frame.geometry : Prints Frame.file (fun a=>a.graph.file) := by
  have s := (copy Frame.file).second
  have dims : Prints Frame.file (fun a=>a.graph.dims) := (Frame.row 0).both ((Frame.row 1).both ((Frame.row 2).both s.first))
  have refs := s.then_ (Rooted.directory.reindex Frame.rooted)
  exact dims.both (s.second.second.first.both (refs.both Frame.archive))
theorem Frame.leaf : Prints Frame.file (fun a=>a.job.source) := by
  have use_ : Prints Frame.file (Use.source ∘ Frame.working) := (Frame.row 6).both (copy Frame.file).first
  exact Frame.geometry.both (use_.both (((Frame.row 1).tallyAdd (Frame.row 2)).both (Frame.row 0)))

def Input.frame (h : Input g) (r : Rooted) (tr : History.Trace g r.node) (positive : 0<r.node.p) : Frame :=
  ⟨h.profile,rebookRooted r (h.book r.node tr),positive⟩

end Paper7.NativeDfsExtension
