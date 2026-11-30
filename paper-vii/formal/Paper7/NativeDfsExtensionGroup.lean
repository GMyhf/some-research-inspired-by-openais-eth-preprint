import Paper7.NativeDfsExtensionTicket
import Paper7.NativeDfsExtensionCursor

/-! Each group issues one real child and uses its returned whole-register
word in the product. The outer frame retains the selected field unchanged. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Physical
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def ticketElement (z : NativeDfsExtension.Ticket) := Element z.profile.toProfile z.issued.w
section Record
attribute [local irreducible] ticketElement
structure Group where
  ticket : NativeDfsExtension.Ticket
  acc : ticketElement ticket
  continuation : Files.Word
end Record
def Group.tail (r : Group) := Files.pair r.ticket.issued.q.rootDims r.continuation
def Group.inner (r : Group) := Files.pair r.ticket.issued.file (Files.pair (Leaf.block r.ticket.use r.acc) r.tail)
def Group.source (r : Group) := Files.pair r.ticket.profile.bytes r.inner
def Group.child (r : Group) : Rooted := ⟨r.ticket.child,r.ticket.issued.q.z.rootV,r.ticket.issued.q.z.rootE,rfl⟩
def Group.event (r : Group) := Event.descend (wrap .node (Files.pair r.ticket.profile.bytes r.child.source)) r.source
attribute [local irreducible] Prints
theorem Group.action : Prints Group.source (Event.code ∘ Group.event) := by
  have src:=(copy Group.source).second
  have env:=(copy Group.source).first
  have issue:Prints Group.source (NativeDfsExtension.Ticket.file ∘ Group.ticket):=env.both src.first
  have child:=issue.then_ (NativeDfsExtension.Ticket.descend.reindex Group.ticket)
  have node:Prints Group.source (fun r=>Files.pair r.ticket.profile.bytes r.child.source):=
    child.first.both (src.second.second.first.both child.second)
  exact (((wrapped .node node).both (copy Group.source)).tag true).tag false

section Record
attribute [local irreducible] ticketElement
structure Answer where
  group : Group
  value : ticketElement group.ticket
end Record
abbrev Answer.z (r : Answer) := r.group.ticket.issued
def Answer.body (r : Answer) := Files.pair r.group.source (Leaf.block r.group.ticket.use r.value)
def Answer.product (r : Answer) : Element r.group.ticket.profile.toProfile r.z.w := NativeDfsGroup.combine true
  (show Element r.group.ticket.profile.toProfile r.z.w from r.group.acc) (show Element r.group.ticket.profile.toProfile r.z.w from r.value)
def Answer.word (r : Answer) := Leaf.block r.group.ticket.use r.product
def Answer.event (r : Answer) := if h:r.z.q.g.val+1<64 then goto r.group.ticket.profile .group
    (Files.pair (r.z.change ⟨r.z.q.g.val+1,h⟩).file (Files.pair r.word r.group.tail))
  else goto r.group.ticket.profile .addressDone (Files.pair r.word r.group.tail)
theorem Answer.multiply : Prints Answer.body Answer.word := by
  let src:=copy Answer.body
  let saved:=src.first.second
  have width:=saved.first.then_ ((NativeDfsActive.Ticket.pointField 7).reindex Answer.z)
  have header:Prints Answer.body (Use.source ∘ fun r=>r.group.ticket.use):=width.both src.first.first
  exact Leaf.operation true (fun r:Answer=>r.group.ticket.use) (fun r=>r.group.acc) (fun r=>r.value) header saved.second.first src.second

attribute [local irreducible] Answer.word NativeDfsActive.Group.geometry NativeDfsActive.NodePoint.bank

theorem Answer.action : Prints Answer.body (Event.code ∘ Answer.event) := by
  let src:=copy Answer.body
  let env:=src.first.first
  let saved:=src.first.second
  let live:=fun r:Answer=>decide (r.z.q.g.val+1<64)
  have prod_:=Answer.multiply
  have inc:Prints Answer.body (fun r=>tally (r.z.q.g.val+1)):=saved.first.first.first.second.successor
  have test_:Prints Answer.body (fun r=>[live r]):=by
    apply ((inc.both (constant _ (tally 64))).then_ (lessThan _ _)).congr
    intro r;simp only [tally,List.length_replicate];rfl
  apply chooseOn Answer.body (Event.code ∘ Answer.event) live test_
  · let q:=Subtype.val (p:=fun r=>live r=true)
    let g:=fun i=>Fin.mk ((q i).z.q.g.val+1) (of_decide_eq_true i.property:(q i).z.q.g.val+1<64)
    have changed:=NativeDfsActive.Ticket.changed (Answer.z∘q) g (saved.first.reindex q) (inc.reindex q)
    have next:=advance .group ((env.reindex q).both (changed.both ((prod_.reindex q).both (saved.second.second.reindex q))))
    apply next.congr;intro i;dsimp only [Function.comp_apply];rw [Answer.event,dif_pos (of_decide_eq_true i.property:i.val.z.q.g.val+1<64)];rfl
  · let q:=Subtype.val (p:=fun r=>live r=false)
    have end_:=advance .addressDone ((env.reindex q).both ((prod_.reindex q).both (saved.second.second.reindex q)))
    apply end_.congr;intro i;dsimp only [Function.comp_apply];rw [Answer.event,dif_neg (of_decide_eq_false i.property:¬i.val.z.q.g.val+1<64)];rfl
end Paper7.NativeDfsExtension.Physical
