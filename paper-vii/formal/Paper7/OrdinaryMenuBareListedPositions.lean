import Paper7.OrdinaryMenuBareQueryBound
import Paper7.OrdinaryMenuBareAddressWords
import Paper7.OrdinaryMenuOriginalLabeledQueries
import Paper7.OrdinaryMenuSignedPhysicalData

/-! Every legal physical high-bit address of a fixed permission host belongs to the actual ordered batch emitted on that very bare input. The count uses the same batch and the maximum of the true nominal precisions. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FixedSigns
open NormalBarrier.QuotientRecovery NativeDfsControl NativeDfsControl.Files
open NativeDfsActive NativeDfsSchedule PermissionModulusSchedule
open LiteralFiles LiteralFiles.Layout LiteralFiles.Layout.RootJob LiteralFiles.FiniteRoot
open FiniteRoot.PhysicalDigits OrdinaryMenuDiagonal.PermissionRaw.PublicQueries
private abbrev three_ : 3≤3:=by decide

def Listed (a:Host) (t p c i:ℕ):Prop:=
  Explicit.address (file a) (tally t) (tally p) (tally c) (tally i)∈batch a

private theorem grid_listed (a:Host) (t:((root a).grid three_).z.points)
    (q:Fin (((root a).grid three_).count t)) (c:Fin (degree (root a).l.scale))
    (i:Fin (((root a).grid three_).w t)) (high:(root a).l.M/16 ≤ i.val):
    Listed a t.val.val q.val c.val i.val:=by
  obtain ⟨k,rfl⟩:∃k:Fin (many three_ (root a)),point three_ ⟨root a,k⟩=t:=
    (Point.Menu.order (widthA three_ (root a)) (widthU three_ (root a))).surjective t
  let z:High_ three_:=⟨⟨⟨⟨⟨root a,k⟩,q⟩,c⟩,i⟩,decide_eq_false (Nat.not_lt.mpr high)⟩
  obtain ⟨v,same,word,_⟩:=all_addresses a z rfl
  have present:address_ v∈batch v.1:=List.mem_ofFn.mpr ⟨v.2,rfl⟩
  rw [same,word] at present
  exact present

private theorem numbers {f:ℕ→ℕ→ℕ→ℕ→Prop} {t t' q q' c c' i i':ℕ}
    (node:t=t') (probe:q=q') (coord:c=c') (digit:i=i') (h:f t q c i):f t' q' c' i':=by
  cases node
  cases probe
  cases coord
  cases digit
  exact h

theorem every_position (a:Host) (t:(signedShape (root a).l).Node)
    (k:Fin ((signedShape (root a).l).many t)) (c:Fin (degree (root a).l.variables_))
    (i:Fin ((signedShape (root a).l).width t)) (high:(root a).l.M/16 ≤ i.val):
    Listed a t.val.val k.val c.val i.val:=by
  let j:=root a
  let q:=SignedGrid.ticket three_ j t k
  let b:=Fin.cast (j.l.actual_degree 3 j.cut).symm c
  let u:=Fin.cast (SignedGrid.clock three_ j t).symm i
  have pointName:q.1.val.val=t.val.val:=SignedGrid.listed three_ j t
  have probeName:q.2.val=k.val:=SignedGrid.ticket_index three_ j t k
  have basisName:b.val=c.val:=Fin.coe_cast (j.l.actual_degree 3 j.cut).symm c
  have digitName:u.val=i.val:=Fin.coe_cast (SignedGrid.clock three_ j t).symm i
  exact numbers (f:=Listed a) pointName probeName basisName digitName
    (grid_listed a q.1 q.2 b u (high.trans_eq digitName.symm))

theorem all_legal (a:Host) (w:Files.Word)
    (valid:w∈OrdinaryMenuDiagonal.PermissionRaw.PublicQueries.requests (file a) (signedShape (root a).l)):w∈batch a:=by
  obtain ⟨t,k,c,i,hi,rfl⟩:=(occurs (root a).l (file a) w).mp valid
  exact every_position a t k c i hi

theorem sized_list (a:Host):
    (∀w∈OrdinaryMenuDiagonal.PermissionRaw.PublicQueries.requests (file a) (signedShape (root a).l),w∈batch a) ∧
    (batch a).length≤(2*2^(root a).l.a)*((root a).l.M*(2*2^(root a).l.a-1)+1)*
      degree (root a).l.variables_*maximum a:=
  ⟨all_legal a,original_bound a⟩

#print axioms grid_listed
#print axioms every_position
#print axioms all_legal
#print axioms sized_list
end Paper7.OrdinaryMenuPublic.FixedSigns
