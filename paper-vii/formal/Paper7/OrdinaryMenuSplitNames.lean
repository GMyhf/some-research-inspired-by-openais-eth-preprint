import Paper7.OrdinaryMenuPublicTarget
import Paper7.OrdinaryMenuMarkerArithmetic
import Paper7.OrdinaryMenuSeatNumbers

/-! Numerical inversion of the common copy allocation. Each marked
copy retains the public cell and the indicated batch of the same cell;
each unmarked copy retains its original copy and slot. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.SeatFiles
open SourceSeats MarkerBatch MarkerHost
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open scoped Classical
attribute [local irreducible] Prints Computes
structure Split where
  a:ℕ
  h:ℕ
  pos:0<a
  z:Seat a 64 (2*OrdinaryMenu.baselineQuarter a h)
namespace Split
abbrev b(p:Split):=OrdinaryMenu.baselineQuarter p.a p.h
abbrev ent(p:Split):Entry:=⟨p.a,2*p.b,p.z⟩
abbrev parts(p:Split):=(halves (h:=p.h) p.pos) p.z.1.2
abbrev full(p:Split):=MarkedSeats.splitSeats (halves (h:=p.h) p.pos) p.z
def raw(p:Split):=pair p.ent.source (pair (tally p.b) (tally p.h))
def copies_(p:Split):=4*p.b
def width(p:Split):=(batches p.a).n
def residual(p:Split):=p.ent.block-p.copies_
theorem part_number (p:Split):
    (((copies p.b).sum ((Order.fin p.h).prod (batches p.a))).name.symm p.parts).val=
      p.ent.block:=by
  change (((copies p.b).sum ((Order.fin p.h).prod (batches p.a))).name.symm
    (((copies p.b).sum ((Order.fin p.h).prod (batches p.a))).name _)).val=_
  rw [Equiv.symm_apply_apply];rfl
theorem split_raw (p:Split):
    match p.parts with
    | .inl q=>p.ent.block=((copies p.b).name.symm q).val
    | .inr v=>p.ent.block=p.copies_+(((Order.fin p.h).prod (batches p.a)).name.symm v).val:=by
  have e:=part_number p
  cases h:p.parts with
  | inl q=>rw [h] at e;exact e.symm
  | inr v=>rw [h] at e;simpa only [copies_,Nat.mul_comm 4] using e.symm
theorem unmarked {p:Split}{c:Copies p.b}(obt:p.parts=.inl c):
    p.ent.block<p.copies_ ∧
    let z:Seat p.a 64 p.b:=((p.z.1.1,c),p.z.2)
    let t:Entry:=⟨p.a,p.b,z⟩
    t.ord.val=p.z.2.val+p.ent.L*(p.ent.block+p.copies_*p.ent.side):=by
  have e:=p.split_raw;rw [obt] at e
  have lt_:=((copies p.b).name.symm c).isLt
  change ((copies p.b).name.symm c).val<p.b*4 at lt_
  constructor
  · dsimp only [copies_];rw [e,Nat.mul_comm];exact lt_
  · dsimp only;rw [Entry.ordinal]
    rw [e]
    change p.z.2.val+p.ent.L*((c.2.val+4*c.1.val)+(p.b*4)*p.ent.side)=
      p.z.2.val+p.ent.L*((c.2.val+4*c.1.val)+(4*p.b)*p.ent.side)
    rw [Nat.mul_comm 4 p.b]
theorem marked {p:Split}{v:Fin p.h×Batch p.a}(obt:p.parts=.inr v):
    let e:=(batches p.a).name.symm v.2
    p.ent.block=p.copies_+(e.val+p.width*v.1.val) ∧
    p.residual/p.width=v.1.val ∧ p.residual%p.width=e.val:=by
  have h:=p.split_raw;rw [obt] at h
  let e:=(batches p.a).name.symm v.2
  change p.ent.block=p.copies_+(e.val+p.width*v.1.val) at h
  have q:p.residual=e.val+p.width*v.1.val:=by unfold residual;omega
  have below:e.val<p.width:=e.isLt
  have pos:0<p.width:=(Nat.zero_le _).trans_lt below
  exact ⟨h,by rw [q,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt below,Nat.zero_add],
    by rw [q,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt below]⟩
theorem batch_fields(p:Split)(b:Vec p.a)(g:Pkt p.a):
    let L:=p.ent.L
    let k:=((batches p.a).name.symm (b,g)).val
    k/L%2=g.1.val ∧ k%L=MarkerFiles.num g.2 ∧ k/(2*L)=MarkerFiles.num b:=by
  let L:=p.ent.L
  let x:=MarkerFiles.num g.2
  let y:=g.1.val
  let z:=MarkerFiles.num b
  have hx:x<L:=(finFunctionFinEquiv (fun i=>MarkerFiles.bitFin (g.2 i))).isLt
  have hy:y<2:=g.1.val_lt
  have Lpos:0<L:=Nat.two_pow_pos _
  have kr:x+L*y+(2*L)*z=x+L*(y+2*z):=by ring
  have kd:(x+L*y+(2*L)*z)/L=y+2*z:=by rw [kr,Nat.add_mul_div_left _ _ Lpos,Nat.div_eq_of_lt hx,Nat.zero_add]
  have less:x+L*y<2*L:=by
    calc x+L*y<L+L*y:=Nat.add_lt_add_right hx _
         _=L*(y+1):=by ring
         _≤L*2:=Nat.mul_le_mul_left L hy
         _=2*L:=Nat.mul_comm ..
  change (x+L*y+(2*L)*z)/L%2=y ∧ (x+L*y+(2*L)*z)%L=x ∧ (x+L*y+(2*L)*z)/(2*L)=z
  exact ⟨by rw [kd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy],
    by rw [kr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx],
    by rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt less,Nat.zero_add]⟩
theorem unit_id(p:Split)(i:Fin p.h)(v:Batch p.a):
    let k:=(MarkedSeats.key p.a 64 p.h).symm (p.z.1.1,i)
    let t:=MarkerHost.port k p.z.2 v
    ((unitNames p.a p.h).name.symm t.1).val=
      MarkerFiles.num (MarkerNames.origin (encode p.z.2) v.2).2+p.ent.L*MarkerFiles.num v.1+
        p.ent.L^2*p.z.2.val+p.ent.L^3*(i.val+p.h*p.ent.side):=by
  dsimp only
  have eq_:=MarkerNames.actual ((MarkedSeats.key p.a 64 p.h).symm (p.z.1.1,i)) p.z.2 v.1 v.2
  change (((publicBlocks p.a p.h).prod ((Order.fin p.ent.L).prod ((bits p.a).prod (bits p.a)))).name.symm
    ((MarkerNames.tags p.a _).symm (MarkerHost.port _ _ _).1)).val = _
  rw [eq_]
  let k:=(MarkedSeats.key p.a 64 p.h).symm (p.z.1.1,i)
  have index_:((publicBlocks p.a p.h).name.symm k).val=i.val+p.h*p.ent.side:=by
    change (((cells p.a 64).prod (Order.fin p.h)).name.symm ((MarkedSeats.key p.a 64 p.h) k)).val=_
    rw [(MarkedSeats.key p.a 64 p.h).apply_symm_apply]
    rfl
  change (MarkerFiles.num (MarkerNames.origin (encode p.z.2) v.2).2+p.ent.L*MarkerFiles.num v.1+
    (p.ent.L*p.ent.L)*p.z.2.val)+(p.ent.L*(p.ent.L*p.ent.L))*((publicBlocks p.a p.h).name.symm k).val=_
  rw [index_]
  ring
end Split
end Paper7.OrdinaryMenuPublic.SeatFiles
#print axioms Paper7.OrdinaryMenuPublic.SeatFiles.Split.marked
#print axioms Paper7.OrdinaryMenuPublic.SeatFiles.Split.unit_id
