import Paper7.NativeDfsRootFrame
import Paper7.NativeDfsActiveProductStep
import Paper7.NativeDfsStackSpace
/-! The group phase makes one real descent; the parent continuation
holds just the current ticket, partial product, root dimensions and
outer finite cursor state. Returning a child block multiplies it at
the creation precision and selects the next group or completed word. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

inductive Phase where
  | node | mesh | point | probe | cursor | group | addressDone | probeDone | pointDone | meshDone
  deriving DecidableEq

def Phase.id:Phase→ℕ
  | .node=>0 | .mesh=>1 | .point=>2 | .probe=>3 | .cursor=>4 | .group=>5
  | .addressDone=>6 | .probeDone=>7 | .pointDone=>8 | .meshDone=>9
def wrap (op:Phase) (s:Word):Word:=false::(Fields.unary op.id++s)
theorem wrapped {α:Type u} (op:Phase) {src dest:α→Word} (p:Prints src dest):Prints src (fun i=>wrap op (dest i)):=
  ((constant src (Fields.unary op.id)).append p).tag false

def Group.rootDims (q:Group):Word:=Files.pair (tally q.z.rootV) (tally q.z.rootE)

section Record
attribute [local irreducible] Ticket.Ring
structure GroupState where
  ticket:Ticket
  value:ticket.Ring
  continuation:Word
end Record
abbrev GroupState.z (r:GroupState):=r.ticket
def GroupState.word (r:GroupState):Word:=block r.z.q.s.scale r.z.w r.z.visit.ell r.value
def GroupState.tail (r:GroupState):Word:=Files.pair r.z.q.rootDims r.continuation
def GroupState.source (r:GroupState):Word:=Files.pair r.z.file (Files.pair r.word r.tail)
def GroupState.child (r:GroupState):Rooted:=⟨r.z.next,r.z.q.z.rootV,r.z.q.z.rootE,rfl⟩
def GroupState.event (r:GroupState):Event:=Event.descend (wrap .node r.child.source) r.source

theorem GroupState.issued:Prints GroupState.source (fun r=>r.event.code):=by
  have src:=copy GroupState.source
  have child:=src.first.then_ (Ticket.descend.reindex GroupState.ticket)
  have node:Prints GroupState.source (fun r=>r.child.source):=src.second.second.first.both child
  exact (((wrapped .node node).both src).tag true).tag false

section Reply
attribute [local irreducible] Ticket.Ring
structure GroupReply where
  frame:GroupState
  y:frame.ticket.Ring
end Reply

attribute [local irreducible] PermissionModulusLift.lifted

def GroupReply.data (r:GroupReply):Mult:=⟨r.frame.z,r.frame.value,r.y,r.frame.tail⟩
def GroupReply.source (r:GroupReply):Word:=StackFile.resume r.frame.source (r.data.word r.y)
def GroupReply.out (r:GroupReply):Event:=
  if h:r.frame.z.q.g.val+1<64 then
    Event.advance (wrap .group (Files.pair (r.frame.z.change ⟨r.frame.z.q.g.val+1,h⟩).file (Files.pair (r.data.word r.data.product) r.frame.tail)))
  else Event.advance (wrap .addressDone (Files.pair (r.data.word r.data.product) r.frame.tail))

theorem GroupReply.resumed:Prints GroupReply.source (fun r=>r.out.code):=by
  let src:=GroupReply.source
  have in_:Prints src (Mult.source∘GroupReply.data):=dropOne (fun _:GroupReply=>true) (Mult.source∘GroupReply.data)
  have stepped:=in_.then_ (Mult.finish.reindex GroupReply.data)
  let ok:=fun r:GroupReply=>decide (r.frame.z.q.g.val+1<64)
  let yes:=fun r:GroupReply=>if h:r.frame.z.q.g.val+1<64 then
    Files.pair (r.frame.z.change ⟨r.frame.z.q.g.val+1,h⟩).file (Files.pair (r.data.word r.data.product) r.frame.tail) else
    Files.pair (r.data.word r.data.product) r.frame.tail
  have shape:∀r:GroupReply,r.data.next=(!ok r)::yes r:=by
    intro r;unfold Mult.next yes ok
    by_cases h:r.frame.z.q.g.val+1<64
    · simp only [show r.data.z.q.g=r.frame.z.q.g from rfl,dif_pos h,decide_eq_true h,Bool.not_true];rfl
    · simp only [show r.data.z.q.g=r.frame.z.q.g from rfl,dif_neg h,decide_eq_false h,Bool.not_false];rfl
  have status:=stepped.congr shape
  have tail:=status.then_ (dropOne (fun r:GroupReply=> !ok r) yes)
  have flag:=status.then_ (NativeDfsLeaf.MaskFile.takeBit (fun r:GroupReply=> !ok r) yes)
  have finish:Prints src (fun r=>wrap .addressDone (yes r)):=wrapped .addressDone tail
  have again:Prints src (fun r=>wrap .group (yes r)):=wrapped .group tail
  let after:=fun r:GroupReply=>if !ok r then wrap .addressDone (yes r) else wrap .group (yes r)
  have selected:Prints src after:=by
    apply chooseOn src after (fun r:GroupReply=> !ok r) flag
    · let h:=Subtype.val (p:=fun r=> (!ok r)=true)
      apply (finish.reindex h).congr;intro i
      change wrap .addressDone _=(if (!ok i.val)=true then _ else _);rw [if_pos i.property]
    · let h:=Subtype.val (p:=fun r=> (!ok r)=false)
      apply (again.reindex h).congr;intro i
      change wrap .group _=(if (!ok i.val)=true then _ else _)
      rw [if_neg (by rw [i.property];decide)]
  apply ((selected.tag false).tag false).congr
  intro r
  by_cases h:r.frame.z.q.g.val+1<64
  · have flag0:(!ok r)=false:=by change (!decide (_<64))=false;rw [decide_eq_true h];rfl
    simp only [GroupReply.out,dif_pos h,Event.code,after,flag0,Bool.false_eq_true,if_false,yes]
  · have flag1:(!ok r)=true:=by change (!decide (_<64))=true;rw [decide_eq_false h];rfl
    simp only [GroupReply.out,dif_neg h,Event.code,after,flag1,if_true,yes]

end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.GroupState.issued
#print axioms Paper7.NativeDfsActive.GroupReply.resumed
