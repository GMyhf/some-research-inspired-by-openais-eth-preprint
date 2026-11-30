import Paper7.NativeDfsLiveStorage
/-! One uniform polynomial bounds the source and emitted bytes of
all nine active controller transitions. The inputs in this finite
signature are exactly the reachable physical frame grammars. -/
noncomputable section
namespace Paper7.NativeDfsActive.Storage
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines NativeDfsLeaf Control Meter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

attribute [local irreducible] Parent.rooted Parent.file NodePoint.bank PermissionModulusLift.lifted NativeDfsOrigin.Table.recordFile
attribute [local irreducible] RingFiles.block NativeDfsLagrange.Original.samples prefixValue probeValue

attribute [local irreducible] Small
set_option maxHeartbeats 600000

theorem Small.wrapped_ {α:Type u} {N:α→ℕ} {a:α→Word} (h:Small N (fun x=>(a x).length)) (p:Phase):
    Small N (fun x=>(wrap p (a x)).length):=by
  simp only [wrap,List.length_cons,List.length_append]
  exact ((Small.const N (Fields.unary p.id).length).add h).add (Small.const N 1)

structure Form where
  Arg:Type
  base:Arg→ℕ
  src:Arg→Word
  out:Arg→Event
  short:Small base (fun p=>(src p).length)
  step (node:Routine) (p:Arg):Transfer node (src p) (out p) 0 0

def sweepForm:Form:=⟨Part,Part.root,fun p=>wrap .mesh p.frame.source,fun p=>p.frame.out,sweep_size.wrapped_ _,
  fun _ p=>Transfer.stage (0:Fin 9) p.frame⟩
def finalForm:Form:=⟨Part,Part.root,fun p=>wrap .meshDone (p.z.finished (p.done_.flatMap (p.z.entries p.vs))).source,
  fun p=>.complete (p.z.finished (p.done_.flatMap (p.z.entries p.vs))).problem.output,recovery_size.wrapped_ _,
  fun _ p=>Transfer.stage (8:Fin 9) (p.z.finished (p.done_.flatMap (p.z.entries p.vs)))⟩
abbrev Mark.return_ (p:Mark):=PointReply.mk p.sampled p.part.todo p.part.bytes
def pointForm:Form:=⟨Mark,Mark.root,fun p=>wrap .pointDone p.return_.source,fun p=>.advance (wrap .mesh p.return_.next.source),
  point_reply_size.wrapped_ _,fun _ p=>Transfer.stage (7:Fin 9) p.return_⟩
def probeForm:Form:=⟨ProbeAt,ProbeAt.root,fun p=>wrap .probe p.frame.source,fun p=>p.frame.out,ProbeAt.parts.1.wrapped_ _,
  fun _ p=>Transfer.stage (2:Fin 9) p.frame⟩
def probeBackForm:Form:=⟨CursorAt,CursorAt.root,fun p=>wrap .probeDone p.back.source,fun p=>.advance (wrap .probe p.back.next.source),
  CursorAt.back_size.wrapped_ _,fun _ p=>Transfer.stage (6:Fin 9) p.back⟩
def cursorForm:Form:=⟨CursorAt,CursorAt.root,fun p=>wrap .cursor p.frame.source,fun p=>p.frame.out,CursorAt.parts.1.wrapped_ _,
  fun _ p=>Transfer.stage (3:Fin 9) p.frame⟩
def groupForm:Form:=⟨GroupAt,GroupAt.root,fun p=>wrap .group p.frame.source,fun p=>p.frame.event,GroupAt.parts.1.wrapped_ _,
  fun _ p=>Transfer.stage (4:Fin 9) p.frame⟩
def groupBackForm:Form:=⟨GroupAt,GroupAt.root,fun p=>p.return_.source,fun p=>p.return_.out,GroupAt.parts.2.1,
  fun _ p=>Transfer.returned p.return_⟩
def sumForm:Form:=⟨GroupAt,GroupAt.root,fun p=>wrap .addressDone p.done_.source,fun p=>.advance (wrap .cursor p.done_.next.source),
  GroupAt.parts.2.2.wrapped_ _,fun _ p=>Transfer.stage (5:Fin 9) p.done_⟩
def form:Fin 9→Form:=![sweepForm,finalForm,pointForm,probeForm,probeBackForm,cursorForm,groupForm,groupBackForm,sumForm]

theorem messages (node:Routine):∃A e:ℕ,∀i:Fin 9,∀x:(form i).Arg,∀M T W:ℕ,
    A*((form i).base x+1)^e≤M→Permit node M T W ((form i).src x) ((form i).out x):=by
  classical
  choose B f fit using fun i:Fin 9=>(form i).short
  let b:=Finset.univ.sup B;let k:=Finset.univ.sup f
  obtain ⟨engine,R,r,kernel⟩:=Control.kernel node
  have poly_:PolyBound (fun N=>b*(N+1)^k+R*(b*(N+1)^k+1)^r):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,poly⟩:=poly_;refine ⟨A,e,?_⟩;intro i x M T W room
  let F:=form i;let n:=F.base x
  have src:(F.src x).length≤b*(n+1)^k:=(fit i x).trans (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ i)) (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Finset.le_sup (Finset.mem_univ i))))
  have bound:=poly n
  have tr:=F.step node x
  obtain ⟨v,hv,ret⟩:=kernel tr
  have bytes: (F.out x).code.length≤(F.src x).length+v:=returned_length ret
  have mono:=Nat.mul_le_mul_left R (Nat.pow_le_pow_left (Nat.add_le_add_right src 1) r)
  change v≤R*((F.src x).length+1)^r+0 at hv
  change A*(n+1)^e≤M at room
  change b*(n+1)^k+R*(b*(n+1)^k+1)^r≤A*(n+1)^e at bound
  change Permit node M T W (F.src x) (F.out x)
  exact ⟨by omega,by omega,0,Nat.zero_le _,0,Nat.zero_le _,tr⟩



theorem active_words (node:Routine):∃A e:ℕ,∀(z:Mesh) (vs:z.Values) (done_ todo:List z.p.points),z.p.order=done_++todo→
    ∀M T W:ℕ,A*(z.p.rooted.length+1)^e≤M→FrameSteps (Permit node M T W) z vs todo (done_.flatMap (z.entries vs)):=by
  obtain ⟨A,e,paid⟩:=messages node
  refine ⟨A,e,?_⟩;intro z vs done_ todo order M T W room
  have sizes:=congrArg List.length order
  rw [List.length_append] at sizes
  let r:Part:=⟨z,vs,done_,todo,by omega,by omega⟩
  refine ⟨paid 0 r M T W room,?_,?_,fun _=>paid 1 r M T W room⟩
  · intro t rest split;have len:=congrArg List.length split;rw [List.length_cons] at len
    let tail:Part:=⟨z,vs,done_,rest,by omega,by omega⟩;let m:Mark:=⟨tail,t⟩
    refine ⟨fun i hi=>paid 3 (ProbeAt.mk m i hi) M T W room,?_,fun j=>paid 4 (CursorAt.mk m j 0) M T W room⟩
    intro j;refine ⟨fun i _=>paid 5 (CursorAt.mk m j i) M T W room,?_,?_⟩
    · intro i _ hit
      let c:=CursorAt.mk m j i;let a:=NativeDfsBudget.Masked.Runtime.Cursor.select_ c.v.point.bank i hit
      change GroupSteps _ (ticketFor c.v m.q.pos a) c.frame.pending (c.vs a)
      intro g;let p:=GroupAt.mk c a g
      exact ⟨paid 6 p M T W room,paid 7 p M T W room⟩
    · intro i _ hit;let c:=CursorAt.mk m j i
      exact paid 8 (GroupAt.mk c (NativeDfsBudget.Masked.Runtime.Cursor.select_ c.v.point.bank i hit) 0) M T W room
  · intro t rest split;have len:=congrArg List.length split;rw [List.length_cons] at len
    let tail:Part:=⟨z,vs,done_,rest,by omega,by omega⟩
    exact paid 2 (Mark.mk tail t) M T W room

end Paper7.NativeDfsActive.Storage
#print axioms Paper7.NativeDfsActive.Storage.active_words
