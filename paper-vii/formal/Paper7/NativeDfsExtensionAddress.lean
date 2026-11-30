import Paper7.NativeDfsExtensionCursor
/-! Finishing an issued address adds its actual whole-register product and
resumes the one saved geometric cursor at its actual successor. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Physical
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
section Record
attribute [local irreducible] visitElement
structure Address where
  cursor : Cursor
  value : visitElement cursor.field cursor.v
end Record
def Address.source (s : Address) :=
  let r:=s.cursor
  Files.pair r.field.bytes (Files.pair (Leaf.block r.use s.value) (Files.pair r.dims r.pending))
def Address.next (s : Address) : Cursor :=
  let r:=s.cursor
  let y:=NativeDfsGroup.combine false (show Element r.field.toProfile r.v.w from r.sum) (show Element r.field.toProfile r.v.w from s.value)
  {r with index:=r.index+1,sum:=y}
def Address.event (s : Address) := Event.advance (wrap .cursor s.next.source)
attribute [local irreducible] Prints NodePoint.bank
theorem Address.action : Prints Address.source (Event.code ∘ Address.event) := by
  have src := (copy Address.source).second
  have mod_ := (copy Address.source).first
  have pend:=src.second.second
  have point:Prints Address.source (fun s=>s.cursor.v.point.file):=pend.first.first.first
  have w:=point.then_ ((NodePoint.field 7).reindex (fun s:Address=>s.cursor.v.point))
  have header:Prints Address.source (Use.source ∘ fun s=>s.cursor.use):=w.both mod_
  have result:=Leaf.operation false (fun s:Address=>s.cursor.use) (fun s=>s.cursor.sum) (fun s=>s.value) header pend.second.second.first src.first
  exact advance .cursor (mod_.both (pend.first.both (pend.second.first.both (result.both (src.second.first.both pend.second.second.second)))))
end Paper7.NativeDfsExtension.Physical
