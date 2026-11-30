import Paper7.PermissionBareWireOrdinal
import Paper7.PermissionBareRecordAtoms
import Paper7.PermissionBareWholeSlots

/-! A physical source occurrence and its chosen end determine exactly
one full class/slot serial. The compiled relation searches the two
short coordinates and rank and reads the chronologically correct
first-fit row, including the same-bucket correction. -/
namespace Paper7.PermissionBareOldSeatRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Public
open PermissionBareSegmentBits PermissionBareRecordRelation PermissionBareWireReads
open PermissionExposedFirstFit PermissionBareWholeSlots
open DNNF.Explicit.NativeLayout (returned)
open PermissionBareSegmentBits (up3 row_ col_ z_)

def search (Q R:Term d) (p:Rel (d+3)):Rel d:=.ex Q (.ex Q.up (.ex R.up.up p))
theorem searched (Q R:Term d) (p:Rel (d+3)) (v:Fin d→ℕ) (m:ℤ→Bool) (cap:ℕ):
    (search Q R p).holds v m cap ↔ ∃r<Q.eval v,∃c<Q.eval v,∃z<R.eval v,p.holds (triple v r c z) m cap:=by
  simp only [search,Rel.holds,Term.lifted,triple]

def cellKey (Q H i:Term d) (r c z:Term d):Rel d:=
  .pure_ (.eq i (key Q H (PermissionBareSegmentBits.shifted r) (PermissionBareSegmentBits.shifted c) z))

def code (A K Q R H i s:Term d) (b:Bool):Rel d:=
  search Q R (.and (cellKey (up3 Q) (up3 H) (up3 s) (row_ d) (col_ d) (z_ d))
    (embed (seat (up3 A) (up3 K) (up3 Q) (up3 R) (up3 i) (row_ d) (col_ d) (z_ d) b)))

theorem checked_ (A K Q R H i s:Term d) (b:Bool) (v:Fin d→ℕ) (m:ℤ→Bool) (cap q:ℕ) [NeZero q] (es:ℕ→Pair q)
    (qq:Q.eval v=q) (hi:i.eval v<K.eval v) (limit:cut (A.eval v) (K.eval v) q (R.eval v)≤cap)
    (bank:returned (R.eval v) (K.eval v) (A.eval v) es m)
    (fit:ordinal (R.eval v) es (i.eval v) b<R.eval v):
    (code A K Q R H i s b).holds v m cap ↔ s.eval v=wire (R.eval v) es (H.eval v) (i.eval v,b):=by
  rw [code,searched,qq]
  let I:=i.eval v;let R₀:=R.eval v;let H₀:=H.eval v
  have real_ (r c:Fin q) (z:ℕ) (hz:z<R₀):
      let w:=triple v r.val c.val z
      (embed (seat (up3 A) (up3 K) (up3 Q) (up3 R) (up3 i) (row_ d) (col_ d) (z_ d) b)).holds w m cap ↔
        (r=owner (es I) b ∧ c=color R₀ es I ∧ z=ordinal R₀ es I b):=by
    let w:=triple v r.val c.val z
    obtain ⟨row,col,slot⟩:=names v r.val c.val z
    have checked:=seat_ok (up3 A) (up3 K) (up3 Q) (up3 R) (up3 i) (row_ d) (col_ d) (z_ d) w m q es r c b
      ((raised ..).trans qq) row col (by simpa only [w,raised] using hi) (by rw [slot,raised];exact hz)
      (by simpa only [w,raised] using bank)
    apply Iff.trans (atom checked (by simpa only [w,raised] using limit))
    simp only [w,raised,slot];rfl
  have key_ (r c z:ℕ):
      (cellKey (up3 Q) (up3 H) (up3 s) (row_ d) (col_ d) (z_ d)).holds (triple v r c z) m cap ↔
        s.eval v=coord q H₀ (4096*r) (4096*c) z:=by
    obtain ⟨ra,ca,za⟩:=names v r c z
    simp only [cellKey,Rel.holds,Test.holds,key_value,PermissionBareSegmentBits.shifted,Term.times_value,Term.eval,raised,qq,ra,ca,za,H₀]
  constructor
  · rintro ⟨r,hr,c,hc,z,hz,at_,p⟩
    obtain ⟨l,g,ord⟩:=(real_ ⟨r,hr⟩ ⟨c,hc⟩ z hz).mp p
    have left_:r=(owner (es I) b).val:=congrArg Fin.val l
    have col_:c=(color R₀ es I).val:=congrArg Fin.val g
    have keyv:=(key_ r c z).mp at_;rw [left_,col_,ord] at keyv;exact keyv
  · intro eq;let r:=owner (es I) b;let c:=color R₀ es I;let z:=ordinal R₀ es I b
    exact ⟨r.val,r.isLt,c.val,c.isLt,z,fit,(key_ ..).mpr eq,(real_ r c z fit).mpr ⟨rfl,rfl,rfl⟩⟩

end Paper7.PermissionBareOldSeatRelation
#print axioms Paper7.PermissionBareOldSeatRelation.checked_
