import Paper7.DNNFExplicitNativeMarkerFields

/-! The marker-side translator emits the same full ownership/copy/slot
address as the genuine marked placement. Its indexed parity sign is
the sign of that very component. -/
namespace Paper7.DNNF.Explicit.CanonicalHost.MarkerFields
open MarkerPoint NativeMarker NativeLayout NativeSeatWords SourceSeats MarkerBatch
open PermissionBarePhysicalField PermissionBareExposureField PermissionBareSegmentAddress
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def copyNumber (Q R:Term k) (d:Digits (Num k)):Num k:=
  let t:=tick Q;let g:=groups Q R;let two:=PermissionBareExposureField.literal 2
  let halfSize:=(((two.mul g).mul t).mul t);let batch:=(t.mul two).mul t
  let within_:=((((d.mask.mul two).add (leading_ Q d)).mul t).add (tail_ Q d))
  (halfSize.add (d.group.mul batch)).add within_

def address (Q R:Term k) (d:Digits (Num k)):Num k:=
  let t:=tick Q
  let r:=turned (wide Q) t d.slot d.row d.col
  let c:=turned (wide Q) t d.slot d.col d.row
  let cellID:=(c.mul (input (wide Q))).add r
  (cellID.mul ((PermissionBareExposureField.literal 4).mul (input R))).add (((copyNumber Q R d).mul t).add d.slot)

theorem copy_ (Q R:Term k) (bits:Digits (Num k)) (e:Fin k→ℕ) (m:ℤ→Bool) (cap N:ℕ) (p:MarkerPoint.Point (a N) (h N))
    (coords:Reads bits e m cap (physical p)) (t:Exact (tick Q) e m cap (T N)) (g:Exact (groups Q R) e m cap (h N)):
    Exact (copyNumber Q R bits) e m cap (copyID (seatOf_ N p).1.2):=by
  obtain ⟨_,s,tail⟩:=batch_fields Q bits e m cap N p coords t
  let two:=lit 2 e m cap
  have offset:=((two.times g).times t).times t
  have page:=coords.group.times ((t.times two).times t)
  have idx:=(((coords.mask.times two).plus s).times t).plus tail
  have eq:copyID (seatOf_ N p).1.2=2*h N*T N*T N+p.group.val*((T N*2)*T N)+
      (((vectorNum _ p.mask).val*2+p.leading.val)*T N+(vectorNum _ p.tail).val):=by
    change copyID ((NativeMarker.split _ _ _).symm (.inr (p.group,(p.mask,p.leading,p.tail))))=_
    rw [marked_copy,batch_number,show OrdinaryMenu.baselineQuarter (a N) (h N)*4=2*h N*T N*T N from copy_base N];rfl
  exact eq.symm ▸ (offset.plus page).plus idx

theorem addr_ (Q R:Term k) (bits:Digits (Num k)) (e:Fin k→ℕ) (m:ℤ→Bool) (cap N:ℕ) (p:MarkerPoint.Point (a N) (h N))
    (fields:Reads bits e m cap (physical p)) (qq:Q.eval e=buckets N) (rr:R.eval e=NativeLayout.capacity N):
    Exact (address Q R bits) e m cap (fullNum N (seatOf_ N p)).val:=by
  obtain ⟨t,g,W_⟩:=header Q R e m cap N qq rr
  have wsize: (wide Q).eval e=64^a N:=W_.trans (width_at N).symm
  have u:=turned_ (wide Q) p.page p.slot wsize t fields.slot fields.row fields.col
  have v:=turned_ (wide Q) p.page.swap p.slot wsize t fields.slot fields.col fields.row
  have W:Exact (input (wide Q)) e m cap (CanonicalHost.W N):=W_ ▸ entered (wide Q) e m cap
  have R₀:Exact (input R) e m cap (NativeLayout.capacity N):=rr ▸ entered R e m cap
  have cp:=copy_ Q R bits e m cap N p fields t g
  rw [full_value];exact (((v.times W).plus u).times ((lit 4 e m cap).times R₀)).plus ((cp.times t).plus fields.slot)

theorem row (Q R:Term k) (i:Num k) (e:Fin k→ℕ) (m:ℤ→Bool) (cap N:ℕ) (p:MarkerPoint.Point (a N) (h N))
    (given:Exact i e m cap (idx N (wire p)).val) (qq:Q.eval e=buckets N) (rr:R.eval e=NativeLayout.capacity N):
    Exact (address Q R (unpack i Q R)) e m cap (fullNum N (MarkerPoint.place N (wire p))).val ∧
      Exact (polarity_ Q (unpack i Q R)) e m cap (MarkerHost.polarity (wire p).1).toNat:=by
  have parsed:=split Q R i e m cap N p given qq rr
  rw [realized,sign_]
  exact ⟨addr_ Q R _ e m cap N p parsed qq rr,(batch_fields Q _ e m cap N p parsed (header Q R e m cap N qq rr).1).1⟩

end Paper7.DNNF.Explicit.CanonicalHost.MarkerFields
#print axioms Paper7.DNNF.Explicit.CanonicalHost.MarkerFields.row
