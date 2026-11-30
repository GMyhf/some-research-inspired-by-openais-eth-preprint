import Paper7.NativeDfsGroupEvaluation
import Paper7.NativeDfsCursorOriginalSum
/-! The hardware traversal's real skip/yield/stop sequence executes
each original address once. A yielded address invokes precisely the
64 group calls. The pending sum is restored from the caller after
all 64 returns. -/
noncomputable section
namespace Paper7.NativeDfsActive.Control
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsLeaf.RingFiles NativeDfsBudget.Masked.Runtime NativePhysicalSlots.Packing

abbrev Work (v:Visit):=Element v.q.s.scale v.w v.ell
abbrev Pick (v:Visit):=v.point.bank.Pick

def ticketFor (v:Visit) (p:0<v.w) (a:Pick v):Ticket:=⟨v,p,a⟩

def yieldedTicket (v:Visit) (p:0<v.w) (i:ℕ) (hit:(Cursor.Visit.mk v.point.bank i).yielded=true):Ticket:=
  ticketFor v p (Cursor.select_ v.point.bank i hit)

theorem exact_address (v:Visit) (p:0<v.w) (i:ℕ) (hit:(Cursor.Visit.mk v.point.bank i).yielded=true):
    (yieldedTicket v p i hit).address=(Cursor.Visit.mk v.point.bank i).words:=by
  let f:=v.point.bank
  have eq:=Cursor.addressed f i hit
  have width:f.n+1=v.w:=Nat.sub_add_cancel p
  change NativePhysicalSlots.File.addressFile (labels f.tag) f.d
    (NativeDfsBudget.Original.address (NativePhysicalSlots.symbols (labels f.tag) f.d) (Cursor.select_ f i hit).val) v.w.size=f.bytes i
  rw [←width]
  exact eq.symm

theorem cursor_at (D:Routine) (r:CursorState):Allows D (wrap .cursor r.source) r.out:=
  ⟨0,0,Transfer.stage (3:Fin 9) r⟩
theorem address_at (D:Routine) (r:AddressReply):Allows D (wrap .addressDone r.source) (.advance (wrap .cursor r.next.source)):=
  ⟨0,0,Transfer.stage (5:Fin 9) r⟩

def accumulated (v:Visit) (value:Pick v→Work v) (i:ℕ):Work v:=((Cursor.menu v.point.bank i).map value).sum
def cursorAt (v:Visit) (value:Pick v→Work v) (tail:Word) (i:ℕ):CursorState:=⟨v,i,accumulated v value i,tail⟩
def cursorDone (v:Visit) (value:Work v) (tail:Word):Word:=wrap .probeDone (Files.pair (v.word value) (Files.pair v.q.rootDims tail))

theorem accum_skip (v:Visit) (value:Pick v→Work v) (i:ℕ) (off:(Cursor.Visit.mk v.point.bank i).yielded=false):
    accumulated v value (i+1)=accumulated v value i:=by
  unfold accumulated;rw [Cursor.next_menu,Cursor.atVisit,dif_neg (by rw [off];decide),List.append_nil]
theorem accum_hit (v:Visit) (value:Pick v→Work v) (i:ℕ) (on:(Cursor.Visit.mk v.point.bank i).yielded=true):
    accumulated v value (i+1)=accumulated v value i+value (Cursor.select_ v.point.bank i on):=by
  unfold accumulated;rw [Cursor.next_menu,Cursor.atVisit,dif_pos on,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]

theorem first_group (v:Visit) (first_:v.q.g=0) (p:0<v.w) (i:ℕ)
    (live:(Cursor.Visit.mk v.point.bank i).yielded=true) (r:CursorState) (hv:r.visit=v) (ix:r.index=i):
    r.group=(groupFrame (yieldedTicket v p i live) 0 1 r.pending).source:=by
  obtain ⟨v',k,sum,outer⟩:=r
  change v'=v at hv;change k=i at ix;subst v';subst k
  let z:=yieldedTicket v p i live
  have same:z.change 0=z:=by rw [←first_];rfl
  change Files.pair (Files.pair v.file (Cursor.Visit.mk v.point.bank i).words) _=Files.pair (z.change 0).file _
  rw [same,Ticket.file]
  rw [show z.address=(Cursor.Visit.mk v.point.bank i).words from exact_address ..];rfl

attribute [local irreducible] PermissionModulusLift.lifted NodePoint.bank Cursor.Frame.bytes Cursor.Frame.after

set_option maxHeartbeats 550000 in
def walkCursor (D:Routine) (v:Visit) (first_:v.q.g=0) (pos:0<v.w) (tail:Word)
    (vals:Pick v→Fin 64→Work v)
    (children:∀a:Pick v,∀g:Fin 64,Evaluation (Allows D)
      (wrap .node (groupChild (ticketFor v pos a) g).source) (block v.q.s.scale v.w v.ell (vals a g)))
    (N:ℕ) (stopped:v.point.bank.slots N=[]) (early:∀j<N,v.point.bank.slots j≠[]) (i:ℕ) (hi : i ≤ N):
    let value:=fun a=>prefixValue (vals a) 64
    Segment (Allows D) (wrap .cursor (cursorAt v value tail i).source) (cursorDone v (accumulated v value N) tail):=by
  let value:=fun a=>prefixValue (vals a) 64
  let r:=cursorAt v value tail i
  have step:=cursor_at D r
  by_cases last_:i=N
  · subst i
    have stop:r.c.halt=true:=(Cursor.stopped v.point.bank N).mpr stopped
    rw [CursorState.out,stop,if_pos rfl] at step
    exact .go step (.done _)
  · have lt:i<N:=by omega
    have stop:r.c.halt=false:=Bool.eq_false_iff.mpr (fun yes=>early i lt ((Cursor.stopped v.point.bank i).mp yes))
    rw [CursorState.out,stop] at step
    simp only [Bool.false_eq_true,if_false] at step
    have next:=walkCursor D v first_ pos tail vals children N stopped early (i+1) (by omega)
    cases hit:r.c.yielded with
    | false=>
      rw [hit,if_neg (by decide:false≠true)] at step
      have sum_:=accum_skip v value i hit
      change Segment _ (wrap .cursor (cursorAt v value tail (i+1)).source) _ at next
      have same:(cursorAt v value tail (i+1)).source=r.payload (CircuitLanguages.Fields.bits r.c.resume):=by
        change Files.pair v.file (Files.pair _ (Files.pair (v.word (accumulated v value (i+1))) _))=_
        rw [sum_];rfl
      rw [same] at next
      exact .go step next
    | true=>
      rw [hit,if_pos rfl] at step
      let a:=Cursor.select_ v.point.bank i hit
      let z:=yieldedTicket v pos i hit
      have groups:=allGroups D z r.pending (vals a) (children a) 0 (by decide)
      have start:=first_group v first_ pos i hit r rfl rfl
      change r.group=(groupFrame z 0 (prefixValue (vals a) 0) r.pending).source at start
      change Segment (Allows D) (wrap .group (groupFrame z 0 (prefixValue (vals a) 0) r.pending).source) _ at groups
      rw [←start] at groups
      let u:AddressReply:=⟨r,value a⟩
      have joined:=address_at D u
      have same:u.next.source=(cursorAt v value tail (i+1)).source:=by
        have h:=accum_hit v value i hit
        change Files.pair v.file (Files.pair _ (Files.pair (v.word (accumulated v value i+value a)) _))=
          Files.pair v.file (Files.pair _ (Files.pair (v.word (accumulated v value (i+1))) _))
        rw [h];rfl
      rw [same] at joined
      exact .go step (groups.join (.go joined next))
termination_by N-i

end Paper7.NativeDfsActive.Control
#print axioms Paper7.NativeDfsActive.Control.walkCursor
