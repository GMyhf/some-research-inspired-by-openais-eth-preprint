import Paper7.NativeDfsFrameOperations
import Paper7.NativeDfsStackOrdinary
/-! The group loop executes the 64 actual descents, resumes their
saved frames with the returned full words and multiplies them in
group order. A segment retains its finite evaluation tree and can
be continued at its physical next address. -/
noncomputable section
namespace Paper7.NativeDfsActive.Control
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsLeaf.RingFiles

def Allows (n:Routine) (x:Word) (y:Event):Prop:=∃t W,Transfer n x y t W

inductive Segment (op:Word→Event→Prop):Word→Word→Type
  | done (x):Segment op x x
  | go {x z y}:op x (.advance z)→Segment op z y→Segment op x y
  | call {x c saved v y}:op x (.descend c saved)→Evaluation op c v→Segment op (resume saved v) y→Segment op x y

def Segment.then_ {op:Word→Event→Prop} {x z:Word} (s:Segment op x z) {y:Word} (after:Evaluation op z y):Evaluation op x y:=
  match s with
  | .done _=>after
  | .go h k=>.advanced h (k.then_ after)
  | .call h v k=>.descended h v (k.then_ after)

def Segment.join {op:Word→Event→Prop} {x z:Word} (s:Segment op x z) {y:Word} (after:Segment op z y):Segment op x y:=
  match s with
  | .done _=>after
  | .go h k=>.go h (k.join after)
  | .call h v k=>.call h v (k.join after)

theorem group_at (D:Routine) (g:GroupState):Allows D (wrap .group g.source) g.event:=
  ⟨0,0,Transfer.stage (4:Fin 9) g⟩
theorem return_at (D:Routine) (r:GroupReply):Allows D r.source r.out:=⟨0,0,.returned r⟩

def groupFrame (z:Ticket) (g:Fin 64) (a:(Element z.q.s.scale z.w z.visit.ell)) (tail:Word):GroupState:=⟨z.change g,a,tail⟩
def groupChild (z:Ticket) (g:Fin 64):Rooted:=
  ⟨(z.change g).next,z.q.z.rootV,z.q.z.rootE,rfl⟩
def afterGroups (z:Ticket) (a:(Element z.q.s.scale z.w z.visit.ell)) (tail:Word):Word:=
  wrap .addressDone (Files.pair (NativeDfsLeaf.RingFiles.block z.q.s.scale z.w z.visit.ell a) (Files.pair z.q.rootDims tail))

theorem change_twice (z:Ticket) (g h:Fin 64):(z.change g).change h=z.change h:=rfl

def prefixValue {R:Type*} [Monoid R] (v:Fin 64→R):ℕ→R
  | 0=>1
  | k+1=>prefixValue v k*v ⟨k%64,Nat.mod_lt _ (by decide)⟩

attribute [local irreducible] PermissionModulusLift.lifted

theorem resumed_product (z:Ticket) (g:Fin 64) (a b:(Element z.q.s.scale z.w z.visit.ell)) (tail:Word):
    (GroupReply.mk (groupFrame z g a tail) b).data.product=a*b:=rfl

def allGroups (D:Routine) (z:Ticket) (tail:Word) (v:Fin 64→(Element z.q.s.scale z.w z.visit.ell))
    (children:∀g,Evaluation (Allows D) (wrap .node (groupChild z g).source)
        (block z.q.s.scale z.w z.visit.ell (v g))) (k:ℕ) (hk:k<64):
    Segment (Allows D) (wrap .group (groupFrame z ⟨k,hk⟩ (prefixValue v k) tail).source)
      (afterGroups z (prefixValue v 64) tail):=by
  let g:Fin 64:=⟨k,hk⟩
  let frame:=groupFrame z g (prefixValue v k) tail
  let reply:=GroupReply.mk frame (v g)
  have prod:reply.data.product=prefixValue v (k+1):=by
    change (GroupReply.mk (groupFrame z g (prefixValue v k) tail) (v g)).data.product=_
    rw [resumed_product,prefixValue]
    exact congrArg (fun h:Fin 64=>prefixValue v k*v h) (Fin.ext (Nat.mod_eq_of_lt hk).symm)
  apply Segment.call (group_at D frame) (children g)
  change Segment (Allows D) reply.source _
  have back:=return_at D reply
  by_cases next:k+1<64
  · have tag:reply.frame.z.q.g.val+1<64:=next
    rw [GroupReply.out,dif_pos tag] at back
    apply Segment.go back
    change Segment (Allows D)
      (wrap .group (Files.pair ((z.change g).change ⟨k+1,next⟩).file
        (Files.pair (block z.q.s.scale z.w z.visit.ell reply.data.product) (Files.pair z.q.rootDims tail)))) _
    rw [change_twice,prod]
    exact allGroups D z tail v children (k+1) next
  · have tag:¬reply.frame.z.q.g.val+1<64:=next
    rw [GroupReply.out,dif_neg tag] at back
    apply Segment.go back
    change Segment (Allows D) (afterGroups z reply.data.product tail) _
    rw [prod,show k+1=64 by omega]
    exact .done _
termination_by 64-k

end Paper7.NativeDfsActive.Control
#print axioms Paper7.NativeDfsActive.Control.allGroups
