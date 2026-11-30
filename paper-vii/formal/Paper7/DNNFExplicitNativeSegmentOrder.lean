import Paper7.DNNFExplicitNativeSegmentNames
import Paper7.PermissionBareVacantRows
import Paper7.PermissionBareVacancyRank

/-! Dense zero-based column, row and rank ordering of the actual full
segment chart. Its complement rank enumerates exactly the original
free segments, without choosing an unspecified permutation. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open SourceSeats ExposureSeats PermissionExposedFirstFit PermissionBareSegmentBits PermissionBareVacantRows
open PermissionBareVacancyRank PermissionExposedCompactRank

def dense (W H:ℕ):((Fin W×Fin W)×Fin H)≃Fin (W*W*H):=
  (Equiv.prodCongr ((Equiv.prodComm _ _).trans finProdFinEquiv) (Equiv.refl _)).trans finProdFinEquiv
theorem dense_value (u:(Fin W×Fin W)×Fin H):(dense W H u).val=(u.1.2.val*W+u.1.1.val)*H+u.2.val:=by
  change u.2.val+H*(u.1.1.val+W*u.1.2.val)=_;ring

def width_ (k:ℕ):=64^(k+2)
theorem full_count (k:ℕ):width_ k=4096*labels k:=by
  change 64^(k+2)=4096*64^k;rw [pow_add];ring

def segmentID (k b:ℕ):= (allSegments k b).trans (dense (width_ k) (reserveCount k b))
theorem physical_id (u:Segment k 64 b):
    let key_:=allSegments k b u
    (segmentID k b u).val=coord (labels k) (reserveCount k b) key_.1.1.val key_.1.2.val key_.2.val:=by
  let key_:=allSegments k b u
  change (dense (width_ k) (reserveCount k b) key_).val=_
  exact (dense_value key_).trans (by unfold coord;rw [←full_count];rfl)

theorem coord_inj {q H r c t r' c' t':ℕ} (rr:r<4096*q) (cc:c<4096*q) (tt:t<H)
    (rr':r'<4096*q) (cc':c'<4096*q) (tt':t'<H) (eq:coord q H r c t=coord q H r' c' t'):
    r=r' ∧ c=c' ∧ t=t':=by
  let U:Fin (4096*q)×Fin (4096*q)×Fin H:=(⟨r,rr⟩,⟨c,cc⟩,⟨t,tt⟩)
  let x:=((U.1,U.2.1),U.2.2)
  let y:(Fin (4096*q)×Fin (4096*q))×Fin H:=((⟨r',rr'⟩,⟨c',cc'⟩),⟨t',tt'⟩)
  have h:dense (4096*q) H x=dense (4096*q) H y:=Fin.ext ((dense_value x).trans (eq.trans (dense_value y).symm))
  have p:=(dense (4096*q) H).injective h
  exact ⟨congrArg (fun z=>z.1.1.val) p,congrArg (fun z=>z.1.2.val) p,congrArg (fun z=>z.2.val) p⟩

variable (N:ℕ) [NeZero N]
def freeFlags:=vacant (capacity N) (wires N) (endpointPair N) (capacity N)
def segCount:=width_ (short N)*width_ (short N)*capacity N

theorem used_id (u:Segment (short N) 64 (pages N)):
    let loc:=(segmentID (short N) (pages N) u).val
    Old (capacity N) (wires N) (endpointPair N) (capacity N) loc ↔ Reserved N u:=by
  dsimp only
  have used:=is_reserved N u;dsimp only at used
  have phys:=physical_id u;dsimp only at phys;rw [used,phys]
  let key_:=allSegments (short N) (pages N) u
  let q:=buckets N;let R:=capacity N
  have r₀:key_.1.1.val<4096*q:=key_.1.1.isLt.trans_eq (full_count _)
  have c₀:key_.1.2.val<4096*q:=key_.1.2.isLt.trans_eq (full_count _)
  constructor
  · rintro ⟨r,c,t,ht,eq,occupied⟩
    obtain ⟨a,b,e⟩:=coord_inj r₀ c₀ key_.2.isLt (Nat.mul_lt_mul_of_pos_left r.isLt (by decide))
      (Nat.mul_lt_mul_of_pos_left c.isLt (by decide)) ht eq
    exact ⟨r,c,a,b,e ▸ occupied⟩
  · rintro ⟨r,c,rr,cc,occupied⟩
    exact ⟨r,c,key_.2.val,key_.2.isLt,by rw [←rr,←cc];rfl,occupied⟩

theorem vacancy_at (u:Segment (short N) 64 (pages N)):
    freeFlags N (segmentID (short N) (pages N) u).val=true ↔ u∉Set.range (place N):=
  (vacancy ..).trans (not_congr (used_id N u))

def freeIndex:Vacant (place N)≃Fin (PermissionExposedCompactRank.rank (freeFlags N) (segCount N)):=by
  let e:=segmentID (short N) (pages N)
  let f:Vacant (place N)≃mark (freeFlags N) (segCount N):={
    toFun:=fun u=>⟨e u.val,(vacancy_at N u.val).mpr u.property⟩
    invFun:=fun j=>⟨e.symm j.val,(vacancy_at N (e.symm j.val)).mp (by change freeFlags N (e (e.symm j.val)).val=true;rw [e.apply_symm_apply];exact j.property)⟩
    left_inv:=fun u=>Subtype.ext (e.symm_apply_apply ..)
    right_inv:=fun j=>Subtype.ext (e.apply_symm_apply ..)}
  exact f.trans (number (freeFlags N) (segCount N))

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.freeIndex
