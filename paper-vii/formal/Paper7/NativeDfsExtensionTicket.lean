import Paper7.NativeDfsExtensionProbe
import Paper7.NativeDfsActiveDescendant

/-! A child creation record retains the original geometry and screened
address and records the true birth width, operand and modulus. Its history
does not acquire an extra field candidate, graph vertex, or edge. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsNetwork NativeDfsNetwork.PacketPorts
open NativeGraphQuery CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints
attribute [local irreducible] NativeGraphLabels.graphTag NativePhysicalSlots.Packing.packets NativePhysicalSlots.Packing.labels

structure Ticket where
  profile : BinaryProfile
  issued : NativeDfsActive.Ticket
  within_ : issued.visit.ordinal<2^profile.e

def Ticket.use (z : Ticket) : Use := ⟨z.profile,z.issued.w,z.issued.positive⟩
def Ticket.arg (z : Ticket) : Probe := ⟨z.use,z.issued.visit.ordinal,z.within_⟩
def Ticket.file (z : Ticket) := Files.pair z.profile.bytes z.issued.file
def Ticket.header (z : Ticket) (j : Fin 14) :=
  if j=5 then 1 else if j=6 then z.profile.n else z.issued.header j
def Ticket.descriptor (z : Ticket) := Files.pair (tuple z.header) (Files.pair z.issued.q.z.geometry (z.arg.payload++z.issued.address))
def Ticket.record (z : Ticket) := true::Files.pair (tally z.issued.w) z.descriptor
def Ticket.archive (z : Ticket) := z.issued.q.z.book++Archive.stamp z.issued.key z.record
def overwrite (n : Node) (xs : Files.Word) : Node := {n with book:=xs}
theorem overwrite_file (n : Node) (xs : Files.Word) : (overwrite n xs).file=Files.pair (tuple n.fields)
    (Files.pair n.graph.raw (Files.pair n.dir xs)) := by cases n;rfl
def Ticket.child (z : Ticket) : Node := overwrite z.issued.next z.archive
def Ticket.childFile (z : Ticket) := Files.pair z.profile.bytes z.child.file

theorem Ticket.old : Prints Ticket.file (NativeDfsActive.Ticket.file ∘ Ticket.issued) := (copy Ticket.file).second
theorem Ticket.issued_width : Prints Ticket.file (fun z=>tally z.issued.w) :=
  Ticket.old.then_ ((NativeDfsActive.Ticket.pointField 7).reindex Ticket.issued)
theorem Ticket.field_file : Prints Ticket.file (Use.source ∘ Ticket.use) := Ticket.issued_width.both (copy Ticket.file).first

theorem Ticket.emits_field (j : Fin 14) : Prints Ticket.file (fun z=>tally (z.header j)) := by
  by_cases five : j=5
  · exact (constant Ticket.file (tally 1)).congr (fun z=>by simp only [Ticket.header,five,if_true])
  by_cases six : j=6
  · apply (Ticket.field_file.then_ (field_count.reindex Ticket.use)).congr
    intro z
    change tally z.profile.n=tally (z.header j)
    rw [Ticket.header,if_neg five,if_pos six]
  apply (Ticket.old.then_ ((NativeDfsActive.Ticket.headerField j).reindex Ticket.issued)).congr
  intro z
  change tally (z.issued.header j)=tally (z.header j)
  rw [Ticket.header,if_neg five,if_neg six]

theorem Ticket.emits_record : Prints Ticket.file Ticket.record := by
  have fields := tuple_written Ticket.file Ticket.header Ticket.emits_field
  have node := Ticket.old.then_ (NativeDfsActive.Ticket.parent_.reindex Ticket.issued)
  have ord : Prints Ticket.file (fun z=>tally z.issued.visit.ordinal) := Ticket.old.first.second
  have arg := (Ticket.field_file.both ord).then_ (probe_bytes.reindex Ticket.arg)
  have dst : Prints Ticket.file Ticket.descriptor := fields.both (node.second.first.both (arg.append Ticket.old.second))
  exact (Ticket.issued_width.both dst).tag true

attribute [local irreducible] Group.geometry Group.origins Ticket.record Ticket.archive

theorem Ticket.child_file (z : Ticket) : z.child.file=Files.pair (tuple z.issued.next.fields)
    (Files.pair z.issued.q.geometry.raw (Files.pair z.issued.q.directory z.archive)) := by
  rw [Ticket.child,overwrite_file]
  rfl

theorem Ticket.descend : Prints Ticket.file Ticket.childFile := by
  let old := Ticket.old
  let file := Ticket.issued
  have node := old.then_ (NativeDfsActive.Ticket.parent_.reindex file)
  have key := old.then_ (NativeDfsActive.Ticket.archiveKey.reindex file)
  have saved : Prints Ticket.file Ticket.archive := by
    unfold Ticket.archive
    exact node.second.second.second.append ((key.both Ticket.emits_record).then_ (Archive.annotated _ _))
  have dims := old.then_ (NativeDfsActive.Ticket.nextHeader.reindex file)
  have group_ := old.then_ (NativeDfsActive.Ticket.group_.reindex file)
  have geo := group_.then_ (Group.sourceBytes.reindex (fun z : Ticket=>z.issued.q))
  have refs := group_.then_ (Group.saved.reindex (fun z : Ticket=>z.issued.q))
  have output : Prints Ticket.file (fun z=>Files.pair z.profile.bytes (Files.pair (tuple z.issued.next.fields)
      (Files.pair z.issued.q.geometry.raw (Files.pair z.issued.q.directory z.archive)))) :=
    (copy Ticket.file).first.both (dims.both (geo.both (refs.both saved)))
  exact output.congr (fun z=>congrArg (Files.pair z.profile.bytes) z.child_file.symm)

theorem Ticket.geometry (z : Ticket) : z.child.graph=z.issued.next.graph := rfl
theorem Ticket.width (z : Ticket) : z.child.p=z.issued.q.z.p+NativeBudget.extra z.issued.q.s.E z.issued.q.at_.point := rfl

end Paper7.NativeDfsExtension
