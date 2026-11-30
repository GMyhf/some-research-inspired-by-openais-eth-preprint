import Paper7.PermissionBareWholeFile

/-! Enumerate every vacant source segment internally by its true rank.
The enumeration is determined by the actual occupied lookup and is
valid for every finite source index type and every fitting first-fit
allocation. -/
namespace Paper7.PermissionBareRankedSource
open SourceSeats ExposureSeats PermissionExposedFirstFit PermissionBareSegmentAddress
open PermissionBareSeedFields PermissionBareWholeSlots PermissionBareVacantRows
open PermissionBareRecordState PermissionBarePortSource PermissionBarePortLookup
open PermissionBarePortNumber PermissionBareVacancyRank DNNF.Explicit.NativeLayout

def room (k b:ℕ):=arraySize (labels k) (reserveCount k b)
def fullSegments (k b:ℕ):Segment k 64 b≃Fin (room k b):=(segmentID k b).trans (finCongr
    (by unfold room arraySize width_ PermissionBareWholeSlots.span;rw [show 64^(k+2)=4096*labels k from full_count k];ring))

theorem in_rank {E:Type} (old:Fin K≃E) (sl:E×Bool↪Segment k 64 b) (es:ℕ→Pair (labels k))
    (fit:∀i:Fin K,∀a,ordinal (reserveCount k b) es i.val a<reserveCount k b)
    (names:∀i:Fin K,∀a,seed (sl (old i,a))=wire (reserveCount k b) es (reserveCount k b) (i.val,a))
    (u:Segment k 64 b):
    vacant (reserveCount k b) K es (reserveCount k b) (seed u)=true ↔ u∉Set.range sl:=by
  rw [PermissionBareVacantRows.vacancy,complete _ _ _ _ _ fit];apply not_congr;constructor
  · rintro ⟨i,a,hit⟩
    exact ⟨(old i,a),(segmentID k b).injective (Fin.ext ((names i a).trans hit))⟩
  · rintro ⟨⟨w,s⟩,eq⟩;let i:=old.symm w
    have at_:old i=w:=old.apply_symm_apply _
    exact ⟨i,s,(names i s).symm.trans (congrArg seed (by rw [at_,eq]))⟩

noncomputable def ranked {E:Type} (sl:E×Bool↪Segment k 64 b) (f:ℕ→Bool)
    (eq:∀u:Segment k 64 b,f (seed u)=true↔u∉Set.range sl):
    Vacant sl≃Fin (PermissionExposedCompactRank.rank f (room k b)):=by
  let p:=fullSegments k b
  let e:Vacant sl≃mark f (room k b):={
    toFun:=fun u=>⟨p u.val,(eq u.val).mpr u.property⟩
    invFun:=fun i=>⟨p.symm i.val,(eq _).mp (by change f (p (p.symm i.val)).val=true;rw [p.apply_symm_apply];exact i.property)⟩
    left_inv:=fun u=>Subtype.ext (p.symm_apply_apply _)
    right_inv:=fun i=>Subtype.ext (p.apply_symm_apply _)}
  exact e.trans (number f (room k b))

theorem reading {E:Type} (sl:E×Bool↪Segment k 64 b) (f:ℕ→Bool)
    (eq:∀u:Segment k 64 b,f (seed u)=true↔u∉Set.range sl) (j:Fin (PermissionExposedCompactRank.rank f (room k b))):
    f (seed ((ranked sl f eq).symm j).val)=true ∧
      PermissionExposedCompactRank.rank f (seed ((ranked sl f eq).symm j).val)=j.val:=
  ⟨(eq _).mpr ((ranked sl f eq).symm j).property,congrArg Fin.val ((ranked sl f eq).apply_symm_apply j)⟩

theorem assigned_ (k b D:ℕ) (own:Fin K×Bool→Fin Z)
    (degree:∀v,Fintype.card {p:Fin K×Bool // own p=v}≤D)
    (slack:D*(Z/labels k+1)+D*(Z/labels k+1)<(reserveCount k b-1)*labels k)
    (i:Fin K) (a:Bool):
    seed (assignment k b D own degree slack (i,a))=wire (reserveCount k b) (ends (q:=labels k) own) (reserveCount k b) (i.val,a):=
  physical_old k b _ _ _

end Paper7.PermissionBareRankedSource
#print axioms Paper7.PermissionBareRankedSource.in_rank
#print axioms Paper7.PermissionBareRankedSource.assigned_
