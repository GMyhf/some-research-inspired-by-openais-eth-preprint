import Paper7.NativeDfsMeteredStack
/-! Uniform charge for the sixty-four group products of one yielded
address, including both issuing each real child and processing its
returned word. The live stack gains one level. -/
noncomputable section
namespace Paper7.NativeDfsActive.Meter
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile Control NativeDfsLeaf.RingFiles

def GroupSteps (op:Rule) (z:Ticket) (tail:Word) (v:Fin 64→Element z.q.s.scale z.w z.visit.ell):Prop:=
  ∀g:Fin 64,let s:=groupFrame z g (prefixValue v g.val) tail;let r:=GroupReply.mk s (v g)
    op (wrap .group s.source) s.event ∧ op r.source r.out

attribute [local irreducible] PermissionModulusLift.lifted

theorem groups (op:Rule) (z:Ticket) (tail:Word) (v:Fin 64→Element z.q.s.scale z.w z.visit.ell)
    (n d:ℕ) (local_:GroupSteps op z tail v) (children:∀g,Run op (wrap .node (groupChild z g).source)
      (block z.q.s.scale z.w z.visit.ell (v g)) n d) (k:ℕ) (hk:k<64):
    Block op (wrap .group (groupFrame z ⟨k,hk⟩ (prefixValue v k) tail).source)
      (afterGroups z (prefixValue v 64) tail) ((64-k)*(n+2)) (d+1):=by
  let g:Fin 64:=⟨k,hk⟩;let s:=groupFrame z g (prefixValue v k) tail;let r:=GroupReply.mk s (v g)
  have prod:r.data.product=prefixValue v (k+1):=by
    change (GroupReply.mk (groupFrame z g (prefixValue v k) tail) (v g)).data.product=_
    rw [resumed_product,prefixValue];exact congrArg (fun h:Fin 64=>prefixValue v k*v h) (Fin.ext (Nat.mod_eq_of_lt hk).symm)
  have entered:Block op (wrap .group s.source) r.source (n+1) (d+1):=Block.descend (local_ g).1 (children g)
  have back:op r.source r.out:=(local_ g).2
  have eqfee:(64-k)*(n+2)=n+2+(64-(k+1))*(n+2):=by
    rw [show 64-k=1+(64-(k+1)) by omega,Nat.add_mul,Nat.one_mul]
  by_cases again:k+1<64
  · have tag:r.frame.z.q.g.val+1<64:=again
    rw [GroupReply.out,dif_pos tag] at back
    change op r.source (.advance (wrap .group (Files.pair ((z.change g).change ⟨k+1,again⟩).file
      (Files.pair (block z.q.s.scale z.w z.visit.ell r.data.product) (Files.pair z.q.rootDims tail))))) at back
    rw [change_twice,prod] at back
    have later:=groups op z tail v n d local_ children (k+1) again
    exact ((entered.join (Block.advance back)).join later).weaken (by rw [eqfee]) (by omega)
  · have tag:¬r.frame.z.q.g.val+1<64:=again
    rw [GroupReply.out,dif_neg tag] at back
    change op r.source (.advance (afterGroups z r.data.product tail)) at back
    rw [prod,show k+1=64 by omega] at back
    exact (entered.join (Block.advance back)).weaken (by rw [eqfee];omega) (by omega)
termination_by 64-k

end Paper7.NativeDfsActive.Meter
#print axioms Paper7.NativeDfsActive.Meter.groups
