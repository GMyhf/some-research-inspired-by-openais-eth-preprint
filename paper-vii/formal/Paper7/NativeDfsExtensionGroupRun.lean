import Paper7.NativeDfsExtensionGroup
import Paper7.NativeDfsMeteredGroups
/-! Each yielded address issues exactly 64 children. Real child returns and
group counter increments incur the original number of physical exchanges. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Contour
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsActive.Meter
open NativeDfsActive (wrap)
open NativeDfsActive.Control (prefixValue change_twice)
open Physical

def moved (z : Ticket) (g : Fin 64) : Ticket := ⟨z.profile,z.issued.change g,z.within_⟩
def groupFrame (z : Ticket) (g : Fin 64) (x : Element z.profile.toProfile z.issued.w) (tail : Files.Word) : Physical.Group := ⟨moved z g,x,tail⟩
def childSource (z : Ticket) (g : Fin 64) := Files.pair z.profile.bytes ((groupFrame z g 0 []).child.source)
def afterGroups (z : Ticket) (x : Element z.profile.toProfile z.issued.w) (tail : Files.Word) := wrap .addressDone
  (Files.pair z.profile.bytes (Files.pair (Leaf.block z.use x) (Files.pair z.issued.q.rootDims tail)))
def replySource (r : Answer) := true::r.body
def GroupSteps (op:Rule) (z:Ticket) (tail:Files.Word) (v:Fin 64→Element z.profile.toProfile z.issued.w):Prop:=
  ∀g:Fin 64,let s:=groupFrame z g (prefixValue v g.val) tail;let r:=Answer.mk s (v g)
    op (wrap .group s.source) s.event ∧ op (replySource r) r.event
theorem product (z:Ticket) (g:Fin 64) (x y:Element z.profile.toProfile z.issued.w) (tail:Files.Word):
    (Answer.mk (groupFrame z g x tail) y).product=x*y:=rfl

theorem groups (op:Rule) (z:Ticket) (tail:Files.Word) (v:Fin 64→Element z.profile.toProfile z.issued.w)
    (n d:ℕ) (local_:GroupSteps op z tail v) (children:∀g,Run op (wrap .node (childSource z g))
      (Leaf.block z.use (v g)) n d) (k:ℕ) (hk:k<64):
    Block op (wrap .group (groupFrame z ⟨k,hk⟩ (prefixValue v k) tail).source)
      (afterGroups z (prefixValue v 64) tail) ((64-k)*(n+2)) (d+1):=by
  let g:Fin 64:=⟨k,hk⟩;let s:=groupFrame z g (prefixValue v k) tail;let r:=Answer.mk s (v g)
  have prod:r.product=prefixValue v (k+1):=by
    change (Answer.mk (groupFrame z g (prefixValue v k) tail) (v g)).product=_
    rw [product,prefixValue];exact congrArg (fun h:Fin 64=>prefixValue v k*v h) (Fin.ext (Nat.mod_eq_of_lt hk).symm)
  have entered:Block op (wrap .group s.source) (replySource r) (n+1) (d+1):=Block.descend (local_ g).1 (children g)
  have back:op (replySource r) r.event:=(local_ g).2
  have eqfee:(64-k)*(n+2)=n+2+(64-(k+1))*(n+2):=by
    rw [show 64-k=1+(64-(k+1)) by omega,Nat.add_mul,Nat.one_mul]
  by_cases again:k+1<64
  · have tag:r.z.q.g.val+1<64:=again
    rw [Answer.event,dif_pos tag] at back
    change op (replySource r) (.advance (wrap .group (Files.pair z.profile.bytes (Files.pair
      ((z.issued.change g).change ⟨k+1,again⟩).file (Files.pair (Leaf.block z.use r.product) (Files.pair z.issued.q.rootDims tail)))))) at back
    rw [change_twice,prod] at back
    have later:=groups op z tail v n d local_ children (k+1) again
    exact ((entered.join (Block.advance back)).join later).weaken (by rw [eqfee]) (by omega)
  · have tag:¬r.z.q.g.val+1<64:=again
    rw [Answer.event,dif_neg tag] at back
    change op (replySource r) (.advance (afterGroups z r.product tail)) at back
    rw [prod,show k+1=64 by omega] at back
    exact (entered.join (Block.advance back)).weaken (by rw [eqfee];omega) (by omega)
termination_by 64-k
end Paper7.NativeDfsExtension.Contour
