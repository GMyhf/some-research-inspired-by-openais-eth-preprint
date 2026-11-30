import Paper7.PermissionBareExposureField
import Paper7.PermissionBareRecordState

/-! The two input fields of the four-slot translator. The occupied
case computes the actual chronological endpoint from the first-fit
bank. The free case recovers the unique unused segment of the given
rank by reading its flag and its one-hot prefix entry. -/
namespace Paper7.PermissionBareSeedFields
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBarePhysicalField PermissionBareRecordRelation PermissionBareSegmentAddress
open SourceSeats ExposureSeats PermissionExposedFirstFit PermissionBareOldSeatRelation
open PermissionBareVacancyLookup PermissionBareVacancyRank PermissionExposedCompactRank
open DNNF.Explicit.NativeLayout PermissionBareSegmentBits PermissionBareWholeSlots

def allocated (A K Q R n i:Term d) (side:Bool):PermissionBarePhysicalField.Field d:=
  ⟨n,code A.up K.up Q.up R.up R.up i.up index side⟩

theorem old_at (A K Q R n i:Term d) (side:Bool) (v:Fin d→ℕ) (m:ℤ→Bool) (cap q:ℕ) [NeZero q]
    (es:ℕ→Pair q) (qq:Q.eval v=q) (inside:i.eval v<K.eval v)
    (limit:PermissionBareWireReads.cut (A.eval v) (K.eval v) q (R.eval v)≤cap)
    (run:returned (R.eval v) (K.eval v) (A.eval v) es m)
    (fits:ordinal (R.eval v) es (i.eval v) side<R.eval v)
    (small:wire (R.eval v) es (R.eval v) (i.eval v,side)<n.eval v):
    Exact (allocated A K Q R n i side) v m cap (wire (R.eval v) es (R.eval v) (i.eval v,side)):=by
  refine ⟨small,?_⟩;intro y;let e:=extend v y
  have h:=checked_ A.up K.up Q.up R.up R.up i.up index side e m cap q es
    ((Term.lifted ..).trans qq) (by simpa only [e,Term.lifted] using inside)
    (by simpa only [e,Term.lifted] using limit) (by simpa only [e,Term.lifted] using run)
    (by simpa only [e,Term.lifted] using fits)
  simpa only [allocated,e,Term.lifted,index_value] using h

theorem physical_old (k b:ℕ) (r c:Fin (labels k)) (j:Fin (reserveCount k b)):
    seed (seatOf k b r c j)=coord (labels k) (reserveCount k b) (4096*r.val) (4096*c.val) j.val:=by
  have named:=seat_name k b r c j
  have full:=physical_id (seatOf k b r c j);dsimp only at full named
  exact full.trans (by rw [named.1,named.2.1,named.2.2])

def vacancy (loc n i:Term d):PermissionBarePhysicalField.Field d:=⟨n,flag loc.up n.up index i.up⟩
theorem free_at (loc n i:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (cap:ℕ) (f:ℕ→Bool) (s:ℕ)
    (tab:PermissionBareVacancyLookup.Table (loc.eval v) (n.eval v) m f)
    (lim:finish (loc.eval v) (n.eval v)≤cap) (inside:s<n.eval v) (isFree:f s=true)
    (ra:i.eval v=rank f s):Exact (vacancy loc n i) v m cap s:=by
  refine ⟨inside,?_⟩;intro y
  have h:=found loc.up n.up index i.up (extend v y) m f cap
    (by simpa only [Term.lifted] using tab) (by simpa only [Term.lifted] using lim)
  simp only [Term.lifted,index_value] at h
  apply h.trans;rw [ra]
  constructor
  · rintro ⟨_,yes,same⟩;rcases lt_trichotomy y s with lt|eq|gt
    · exact False.elim ((ordered f lt yes).ne same.symm)
    · exact eq
    · exact False.elim ((ordered f gt isFree).ne same)
  · rintro rfl;exact ⟨inside,isFree,rfl⟩

end Paper7.PermissionBareSeedFields
#print axioms Paper7.PermissionBareSeedFields.old_at
#print axioms Paper7.PermissionBareSeedFields.free_at
