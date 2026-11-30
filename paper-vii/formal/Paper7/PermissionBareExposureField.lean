import Paper7.PermissionBareSegmentAddress
import Paper7.PermissionBarePacketFields

/-! Translate an actual occupied or free segment lookup into its whole
compact physical seat. The translator reads every word digit from the
numeric class, divides the local ordinal into copy and narrow slot,
and performs the requested turn and packet reversal. -/
namespace Paper7.PermissionBareExposureField
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open SourceSeats ExposureSeats PermissionExposedFirstFit PermissionBareSegmentAddress
open PermissionBarePhysicalField DNNF.Explicit.NativeSeatWords

def wide (Q:Term d):Term d:=(Term.constant 4096).times Q
def narrow (Q:Term d):PermissionBarePhysicalField.Field d:=sixthRoot Q
def literal (n:ℕ):PermissionBarePhysicalField.Field d:=input (.constant n)
def wideSlot (Q:Term d):PermissionBarePhysicalField.Field d:=(literal 4).mul (narrow Q)
def row_ (Q H:Term d) (z:PermissionBarePhysicalField.Field d):PermissionBarePhysicalField.Field d:=(z.quot (input H)).rem (input (wide Q))
def col (Q H:Term d) (z:PermissionBarePhysicalField.Field d):PermissionBarePhysicalField.Field d:=(z.quot (input H)).quot (input (wide Q))
def copy (Q H:Term d) (z:PermissionBarePhysicalField.Field d):PermissionBarePhysicalField.Field d:=(z.rem (input H)).quot (narrow Q)
def shortSlot (Q H:Term d) (z:PermissionBarePhysicalField.Field d):PermissionBarePhysicalField.Field d:=(z.rem (input H)).rem (narrow Q)

theorem lit (n:ℕ) (v:Fin d→ℕ) (m:ℤ→Bool) (cap:ℕ):Exact (literal n) v m cap n:=entered _ _ _ _
theorem scale_ (Q:Term d) (v:Fin d→ℕ) {k:ℕ} (q:Q.eval v=64^k):(wide Q).eval v=64^(k+2):=by
  rw [wide,Term.times_value,q,pow_add];change 4096*64^k=64^k*4096;ring
theorem sixth_ (k:ℕ):64^k=(2^k)^6:=by rw [←pow_mul,Nat.mul_comm,pow_mul];rfl
theorem clock_ (Q:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (cap:ℕ) (q:Q.eval v=64^k):
    Exact (narrow Q) v m cap (2^k) ∧ Exact (wideSlot Q) v m cap (2^(k+2)):=by
  have t:=root_ Q v m cap (2^k) (q.trans (sixth_ k))
  refine ⟨t,?_⟩;have mul:4*2^k=2^(k+2):=by rw [pow_add];ring
  exact mul ▸ (lit 4 v m cap).times t

theorem split_ (Q H:Term d) (z:PermissionBarePhysicalField.Field d) (v:Fin d→ℕ) (m:ℤ→Bool) (cut:ℕ) (s:Segment k 64 b)
    (qq:Q.eval v=64^k) (hh:H.eval v=reserveCount k b) (loc:Exact z v m cut (seed s)):
    Exact (row_ Q H z) v m cut (name (cell (seat s 0)).1) ∧ Exact (col Q H z) v m cut (name (cell (seat s 0)).2) ∧
    Exact (copy Q H z) v m cut (copyID s.1.2) ∧ Exact (shortSlot Q H z) v m cut s.2.val:=by
  have h:Exact (input H) v m cut (reserveCount k b):=hh ▸ entered H v m cut
  have W:Exact (input (wide Q)) v m cut (64^(k+2)):=scale_ Q v qq ▸ entered (wide Q) v m cut
  have hp:0<reserveCount k b:=Nat.zero_lt_of_lt ((within k b).symm (s.1.2,s.2)).isLt
  have wp:0<64^(k+2):=Nat.pow_pos (by decide)
  have t:=(clock_ Q v m cut qq).1
  have factor:=parts s
  exact ⟨factor.1 ▸ (loc.div h hp).mod W wp,factor.2.1 ▸ (loc.div h hp).div W wp,
    factor.2.2.1 ▸ (loc.mod h hp).div t (Nat.two_pow_pos k),
    factor.2.2.2 ▸ (loc.mod h hp).mod t (Nat.two_pow_pos k)⟩

def word (Q H:Term d) (z:PermissionBarePhysicalField.Field d) (o:Fin 4) (second:Bool):PermissionBarePhysicalField.Field d:=
  let u:=row_ Q H z;let v:=col Q H z
  turned (wide Q) (wideSlot Q) (literal o.val) (if second then v else u) (if second then u else v)
def slot (Q H:Term d) (z:PermissionBarePhysicalField.Field d) (off:Fin 4) (rev:Bool):PermissionBarePhysicalField.Field d:=
  let x:=((literal 4).mul (shortSlot Q H z)).add (literal off.val)
  if rev then (wideSlot Q).sub (x.add (literal 1)) else x

def program (Q H:Term d) (z:PermissionBarePhysicalField.Field d) (mask₀ offset:Fin 4) (rev:Bool):PermissionBarePhysicalField.Field d:=
  let r:=word Q H z mask₀ false;let c:=word Q H z mask₀ true
  let cellID:=(c.mul (input (wide Q))).add r
  (cellID.mul ((literal 4).mul (input H))).add (((copy Q H z).mul (wideSlot Q)).add (slot Q H z offset rev))

theorem mapped (Q H:Term d) (z:PermissionBarePhysicalField.Field d) (v:Fin d→ℕ) (m:ℤ→Bool) (cut:ℕ) (u:Segment k 64 b)
    (mask₀ offset:Fin 4) (rev:Bool) (s:Seat (k+2) 64 b) (qq:Q.eval v=64^k) (hh:H.eval v=reserveCount k b)
    (loc:Exact z v m cut (seed u)) (cells:cell s=turn (PermissionBareExposureWords.mask k mask₀) (cell (seat u 0)))
    (cp:s.1.2=u.1.2) (ls:s.2=pos u.2 offset):
    Exact (program Q H z mask₀ offset rev) v m cut (addr (orient rev s)):=by
  obtain ⟨rr,cc,cpy,n⟩:=split_ Q H z v m cut u qq hh loc
  have wide_:=scale_ Q v qq;let x:=PermissionBareExposureWords.mask k mask₀
  have t:=(clock_ Q v m cut qq).2
  have mask_:Exact (literal mask₀.val) v m cut x.val:=lit .. 
  let c:=cell (seat u 0)
  have row_:Exact (word Q H z mask₀ false) v m cut (name (cell s).1):=by
    rw [cells];exact turned_ _ c x wide_ t mask_ rr cc
  have col_:Exact (word Q H z mask₀ true) v m cut (name (cell s).2):=by
    rw [cells];exact turned_ _ c.swap x wide_ t mask_ cc rr
  have s₀:4*u.2.val+offset.val=s.2.val:=(congrArg Fin.val ls).symm
  have before_:Exact (((literal 4).mul (shortSlot Q H z)).add (literal offset.val)) v m cut s.2.val:=
    s₀ ▸ ((lit 4 v m cut).times n).plus (lit offset.val v m cut)
  have at_:Exact (slot Q H z offset rev) v m cut (if rev then 2^(k+2)-(s.2.val+1) else s.2.val):=by
    cases rev
    · exact before_
    · exact t.minus (before_.plus (lit 1 v m cut))
  have W:Exact (input (wide Q)) v m cut (64^(k+2)):=wide_ ▸ entered (wide Q) v m cut
  have ht:Exact ((literal 4).mul (input H)) v m cut (reserveCount (k+2) b):=by
    rw [height_];exact (lit 4 v m cut).times (hh ▸ entered H v m cut)
  rw [actual];rw [cp];exact (((col_.times W).plus row_).times ht).plus ((cpy.times t).plus at_)

end Paper7.PermissionBareExposureField
#print axioms Paper7.PermissionBareExposureField.mapped
