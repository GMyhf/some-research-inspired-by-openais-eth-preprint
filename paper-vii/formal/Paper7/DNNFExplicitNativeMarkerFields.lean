import Paper7.DNNFExplicitNativeMarkerDigits
import Paper7.PermissionBareExposureField

/-! Unpack the compact signed half by actual source arithmetic. The
copy count, words, group, slot, orbit and physical side are all
calculated from the measured capacity and row number. -/
namespace Paper7.DNNF.Explicit.CanonicalHost.MarkerFields
open MarkerPoint NativeMarker NativeLayout SourceSeats MarkerBatch
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open PermissionBarePhysicalField PermissionBareExposureField
abbrev Num (k:ℕ):=PermissionBarePhysicalField.Field k

def tick (Q:Term k):Num k:=sixthRoot (wide Q)
def groups (Q R:Term k):Num k:=let t:=tick Q;(input R).quot ((t.mul t).mul t)
def unpack (i:Num k) (q r:Term k):Digits (Num k):=
  let t:=tick q;let g:=groups q r;let W:=input (wide q);let two:=PermissionBareExposureField.literal 2
  let base:=i.quot two;let u:=base.quot t;let v:=u.quot t;let b:=v.quot t;let p:=b.quot g
  ⟨i.rem two,base.rem t,u.rem t,v.rem t,b.rem g,p.rem W,p.quot W⟩

structure Reads (u:Digits (Num k)) (e:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (p:Digits ℕ):Prop where
  side:Exact u.side e m cap p.side
  dest:Exact u.dest e m cap p.dest
  mask:Exact u.mask e m cap p.mask
  slot:Exact u.slot e m cap p.slot
  group:Exact u.group e m cap p.group
  row:Exact u.row e m cap p.row
  col:Exact u.col e m cap p.col

theorem header (Q R:Term k) (e:Fin k→ℕ) (m:ℤ→Bool) (cap N:ℕ)
    (qq:Q.eval e=buckets N) (rr:R.eval e=NativeLayout.capacity N):
    Exact (tick Q) e m cap (T N) ∧ Exact (groups Q R) e m cap (h N) ∧ (wide Q).eval e=W N:=by
  have width_:(wide Q).eval e=W N:=(scale_ Q e qq).trans (width_at N)
  have t:=root_ (wide Q) e m cap (T N) (width_.trans (slot_sixth N).symm)
  have co:Exact (input R) e m cap (h N*(T N)^3):=(rr.trans (cap_cubic N)) ▸ entered R e m cap
  have pos:0<T N:=Nat.two_pow_pos _
  have g:=co.div ((t.times t).times t) (Nat.mul_pos (Nat.mul_pos pos pos) pos)
  have done_:(h N*T N^3)/(T N*T N*T N)=h N:=by
    rw [show T N*T N*T N=T N^3 by ring,Nat.mul_div_cancel _ (Nat.pow_pos pos)]
  exact ⟨t,done_ ▸ g,width_⟩

theorem raw (Q R:Term k) (i:Num k) (e:Fin k→ℕ) (m:ℤ→Bool) (cap N:ℕ) (y:ℕ) (given:Exact i e m cap y)
    (qq:Q.eval e=buckets N) (rr:R.eval e=NativeLayout.capacity N) (group_:0<h N):
    Reads (unpack i Q R) e m cap (separate y (W N) (h N) (T N)):=by
  obtain ⟨t,g,w⟩:=header Q R e m cap N qq rr
  have two:=lit 2 e m cap
  have size:Exact (input (wide Q)) e m cap (W N):=w ▸ entered (wide Q) e m cap
  have p:0<T N:=Nat.two_pow_pos _
  have wp:0<W N:=(Nat.pow_pos (by decide:0<64)).trans_eq (width_at N)
  have whole:=given.div two (by decide)
  have a:=whole.div t p;have b:=a.div t p;have c:=b.div t p;have d:=c.div g group_
  exact ⟨given.mod two (by decide),whole.mod t p,a.mod t p,b.mod t p,c.mod g group_,d.mod size wp,d.div size wp⟩

noncomputable def physical (p:MarkerPoint.Point a₀ h₀):Digits ℕ:=
  ⟨(wire p).2.toNat,(vectorNum _ (zeroWord p)).val,(vectorNum _ p.mask).val,p.slot.val,
    p.group.val,PermissionBareSegmentAddress.name p.page.1,PermissionBareSegmentAddress.name p.page.2⟩

theorem split (Q R:Term k) (i:Num k) (e:Fin k→ℕ) (m:ℤ→Bool) (cap N:ℕ) (p:MarkerPoint.Point (a N) (h N))
    (given:Exact i e m cap (idx N (wire p)).val) (qq:Q.eval e=buckets N) (rr:R.eval e=NativeLayout.capacity N):
    Reads (unpack i Q R) e m cap (physical p):=by
  have raw_:=raw Q R i e m cap N _ given qq rr (Nat.zero_lt_of_lt p.group.isLt)
  rw [digits] at raw_;exact raw_

theorem restored (u:Vec a₀):encode (vectorNum a₀ u)=u:=(NativeMarker.decoded _).symm.trans ((vectorNum a₀).symm_apply_apply u)

def polarity_ (Q:Term k) (bits:Digits (Num k)):Num k:=signValue (tick Q) bits.mask bits.dest
def leading_ (Q:Term k) (bits:Digits (Num k)):Num k:=(bits.side.add (polarity_ Q bits)).rem (PermissionBareExposureField.literal 2)
def tail_ (Q:Term k) (bits:Digits (Num k)):Num k:=normalized (tick Q) bits.slot bits.dest (leading_ Q bits)

theorem batch_fields (Q:Term k) (bits:Digits (Num k)) (e:Fin k→ℕ) (m:ℤ→Bool) (cap N:ℕ) (p:MarkerPoint.Point (a N) (h N))
    (fields:Reads bits e m cap (physical p)) (t:Exact (tick Q) e m cap (T N)):
    Exact (polarity_ Q bits) e m cap (positive p).toNat ∧ Exact (leading_ Q bits) e m cap p.leading.val ∧
      Exact (tail_ Q bits) e m cap (vectorNum _ p.tail).val:=by
  let b:=vectorNum _ p.mask;let d:=vectorNum _ (zeroWord p)
  have sg:=signed_field b d t fields.mask fields.dest
  have sign_:Exact (polarity_ Q bits) e m cap (positive p).toNat:=by
    change Exact _ _ _ _ (decide (dot p.mask (zeroWord p)=0)).toNat
    simpa only [b,d,restored] using sg
  have l:Exact (leading_ Q bits) e m cap p.leading.val:=(recover_lead p) ▸ (fields.side.plus sign_).mod (lit 2 e m cap) (by decide)
  have tail:=normalized_field p.slot d p.leading t fields.slot fields.dest l
  have eq:NativeMarker.normal (encode p.slot) (p.leading,encode d)=p.tail:=by rw [show encode d=zeroWord p from restored _,recover_tail]
  exact ⟨sign_,l,(congrArg (fun z:Vec (a N)=>(vectorNum _ z).val) eq) ▸ tail⟩

end Paper7.DNNF.Explicit.CanonicalHost.MarkerFields
#print axioms Paper7.DNNF.Explicit.CanonicalHost.MarkerFields.batch_fields
