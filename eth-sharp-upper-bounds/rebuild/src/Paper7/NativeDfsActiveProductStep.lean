import Paper7.NativeDfsActiveTicket
import Paper7.NativeDfsLeafRingFiles
/-! For every original point, probe and screened address there are
64 group calls. Advance the finite group number and multiply the
whole returned coordinate word into the retained product. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

def Group.change (q:Group) (g:Fin 64):Group:={q with g:=g}
def Visit.change (v:Visit) (g:Fin 64):Visit:={v with group:=v.group.change g}
def Ticket.change (z:Ticket) (g:Fin 64):Ticket:={z with visit:=z.visit.change g}

theorem Ticket.changed {α:Type u} {src:α→Word} (z:α→Ticket) (g:α→Fin 64)
    (data:Prints src (Ticket.file∘z)) (num:Prints src (fun i=>tally (g i).val)):
    Prints src (fun i=>((z i).change (g i)).file):=
  (((data.first.first.first.both num).both data.first.second).both data.second)

theorem Ticket.arithmeticField (j:Fin 5):Prints Ticket.file (fun z=>tally (params z.q.s.scale z.w z.visit.ell 2 0 j)):=by
  fin_cases j
  · exact Ticket.parentField 3
  · exact Ticket.pointField 7
  · exact Ticket.parentField 7
  · exact constant Ticket.file (tally 2)
  · exact constant Ticket.file []

theorem Ticket.arithmeticHead:Prints Ticket.file (fun z=>head z.q.s.scale z.w z.visit.ell):=
  emits_header Ticket.file (by decide:5≤252) _ Ticket.arithmeticField 5 le_rfl

def Ticket.Ring (z:Ticket):Type:=Element z.q.s.scale z.w z.visit.ell

section Record
attribute [local irreducible] Ticket.Ring
structure Mult where
  ticket:Ticket
  acc:ticket.Ring
  child:ticket.Ring
  continuation:Word
end Record

attribute [local irreducible] PermissionModulusLift.lifted

abbrev Mult.z (m:Mult):=m.ticket
def Mult.word (m:Mult) (x:Element m.z.q.s.scale m.z.w m.z.visit.ell):Word:=block m.z.q.s.scale m.z.w m.z.visit.ell x
def Mult.parent (m:Mult):Word:=Files.pair m.z.file (Files.pair (m.word m.acc) m.continuation)
def Mult.source (m:Mult):Word:=Files.pair m.parent (m.word m.child)

def Mult.product (m:Mult):Element m.z.q.s.scale m.z.w m.z.visit.ell:=NativeDfsGroup.combine true
  (show Element m.z.q.s.scale m.z.w m.z.visit.ell from m.acc) (show Element m.z.q.s.scale m.z.w m.z.visit.ell from m.child)

theorem Mult.value:Prints Mult.source (fun m=>m.word m.product):=by
  have s:=copy Mult.source
  have hdr:=s.first.first.then_ (Ticket.arithmeticHead.reindex Mult.z)
  exact computed true (fun m:Mult=>m.z.q.s.scale) (fun m=>m.z.w) (fun m=>m.z.visit.ell) (fun m=>m.acc) (fun m=>m.child)
    hdr s.first.second.first s.second

def Mult.next (m:Mult):Word:=
  if h:m.z.q.g.val+1<64 then
    false::Files.pair (m.z.change ⟨m.z.q.g.val+1,h⟩).file (Files.pair (m.word m.product) m.continuation)
  else true::Files.pair (m.word m.product) m.continuation

theorem Mult.finish:Prints Mult.source Mult.next:=by
  let ok:=fun m:Mult=>decide (m.z.q.g.val+1<64)
  let src:=copy Mult.source
  have group_:Prints Mult.source (fun m=>tally m.z.q.g.val):=src.first.first.first.first.second
  have inc:=group_.successor
  have test_:Prints Mult.source (fun m=>[ok m]):=by
    apply ((inc.both (constant Mult.source (tally 64))).then_ (lessThan _ _)).congr
    intro m;simp only [tally,List.length_replicate];rfl
  apply chooseOn Mult.source Mult.next ok test_
  · let h:=Subtype.val (p:=fun m=>ok m=true)
    let g:=fun i=>Fin.mk ((h i).z.q.g.val+1) (of_decide_eq_true i.property: (h i).z.q.g.val+1<64)
    have changed:=Ticket.changed (Mult.z∘h) g (src.first.first.reindex h) (inc.reindex h)
    have result:= (changed.both ((Mult.value.reindex h).both (src.first.second.second.reindex h))).tag false
    apply result.congr;intro i
    dsimp only [Function.comp_apply];rw [Mult.next,dif_pos (of_decide_eq_true i.property:i.val.z.q.g.val+1<64)]
  · let h:=Subtype.val (p:=fun m=>ok m=false)
    have result:=((Mult.value.reindex h).both (src.first.second.second.reindex h)).tag true
    apply result.congr;intro i
    dsimp only [Function.comp_apply];rw [Mult.next,dif_neg (of_decide_eq_false i.property:¬i.val.z.q.g.val+1<64)]
end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.Mult.finish
