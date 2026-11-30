import Paper7.DNNFExplicitNativeJoinedFile
import Paper7.DNNFExplicitNativeCanonicalMenus

/-! The dense row shared by the two tables is exactly the edge
isomorphism used in the two native observations. The original
subdivision endpoints, ordinary pads and signed batches all retain
their actual component and geometric side. -/
noncomputable section
namespace Paper7.DNNF.Explicit.CanonicalHost.CommonRows
open SourceSeats ExposureSeats NativeLayout PermissionBarePortNumber
open PermissionBarePortSource PermissionBareSegmentAddress JoinedSeats
variable (N:ℕ) [NeZero N]
abbrev ports:=Wires (NativeLayout.place N)
abbrev whole:=(HalfEdge N)⊕(marker N×Bool)
def xPort:ExposedFile.SourcePort N≃ports N:=PermissionBarePortSource.rename_ (wireId N).symm (freeIndex N).symm
def xId:ports N≃Fin (4*S N):=(((xPort N).symm.trans (enumerated _ _)).trans (finCongr (ExposedFile.full_length N)))
def hId:whole N≃Fin (4*S N):=(((Equiv.sumCongr (edgeIndex N) (MarkerPoint.idx N)).trans finSumFinEquiv).trans (finCongr (by omega)))

theorem x_old (w:Wire N) (b:Bool):(xId N (.inl (w,b))).val=2*(wireId N w).val+b.toNat:=by
  exact printed _ _ (.old b) (wireId N w)
theorem x_aux (u:ExposureSeats.Units (NativeLayout.place N)) (b:Bool):
    (xId N (.inr (u,b))).val=2*(wires N+(exposedNum N u).val)+b.toNat:=by
  rcases u with ⟨w,j⟩|⟨p,j⟩
  · rw [special_number];exact printed _ _ (.special j b) (wireId N w)
  · rw [free_number]
    apply (PermissionBarePortNumber.printed (wires N) (freeCount N) (.free j b) (freeIndex N p)).trans
    change 2*(wires N+(3*wires N+(2*(freeIndex N p).val+j.val)))+b.toNat=_
    have v:(freeIndex N p).val=PermissionExposedCompactRank.rank (freeFlags N) (segmentID _ _ p.val).val:=rfl
    rw [v];omega

theorem h_base (p:HalfEdge N):(hId N (.inl p)).val=(edgeIndex N p).val:=rfl
theorem h_marker (p:marker N×Bool):(hId N (.inr p)).val=2*S N+(MarkerPoint.idx N p).val:=rfl

def change_:ports N≃whole N:=NativeRename.endpoints (shared N) (Wire N×Bool)
theorem same_ (u:ports N):hId N (change_ N u)=xId N u:=by
  apply Fin.ext
  rcases u with ⟨w,b⟩|⟨a,b⟩
  · exact (old_number N w b).trans (x_old N w b).symm
  · obtain ⟨v,rfl⟩:=(shared N).symm.surjective a
    have eq: (exposedNum N ((shared N).symm v)).val=(hiddenNum N v).val:=by
      rw [←common_number,Equiv.apply_symm_apply]
    rw [x_aux,eq];rcases v with p|p
    · change (hId N (NativeRename.endpoints _ _ _)).val=_
      rw [NativeRename.ends_left,h_base,pad_number];rfl
    · change (hId N (NativeRename.endpoints _ _ _)).val=_
      rw [NativeRename.ends_right,h_marker,MarkerPoint.numbered]
      change 2*S N+(2*(NativeMarker.componentNum _ _ p).val+b.toNat)=
        2*(wires N+(pads N+(NativeMarker.componentNum _ _ p).val))+b.toNat
      have h:=half_count N;omega

def physicalSign:whole N→ℕ
  | .inl _=>1 | .inr (u,_)=> (MarkerHost.polarity u).toNat

theorem native_hidden (R:Type) [CommRing R] (z:Variable N→Bool) (u:whole N):
    hiddenValue N (hId N u).val=(fullNum N ((MarkedSeats.wire (split N) (baseline N R z) (base N R z)).symm u)).val ∧
      polarityValue N (hId N u).val=physicalSign N u:=by
  rcases u with p|p
  · rw [h_base,hiddenValue,polarityValue,if_pos (edgeIndex N p).isLt,if_pos (edgeIndex N p).isLt,serial,←expanded]
    exact ⟨rfl,rfl⟩
  · rw [h_marker,hiddenValue,polarityValue,if_neg (by omega:¬2*S N+(MarkerPoint.idx N p).val<2*S N),
      if_neg (by omega:¬2*S N+(MarkerPoint.idx N p).val<2*S N),Nat.add_sub_cancel_left,
      markerValues,dif_pos (MarkerPoint.idx N p).isLt,Equiv.symm_apply_apply];exact ⟨rfl,rfl⟩

theorem native_exposed (p:ports N):
    PermissionBarePortLookup.result (ExposedFile.physical N true) (xId N p).val=
      addr (orient true (positions (NativeLayout.place N) (core N) p)):=by
  let u:=(xPort N).symm p
  have eq:PermissionBarePortLookup.result (ExposedFile.physical N true) (xId N p).val=ExposedFile.physical N true u:=
    PermissionBarePortLookup.at_result _ u
  apply eq.trans;change addr (orient true (positions _ _ (xPort N ((xPort N).symm p))))=_
  rw [Equiv.apply_symm_apply]

theorem shared_edge (R:Type) [CommRing R] (z:Variable N→Bool) (p:ports N):
    (rename_ N R z).edges p=change_ N p:=rfl

theorem both (R:Type) [CommRing R] (z:Variable N→Bool) (p:ports N):
    let r:=(xId N p).val
    output N r=JoinedSeats.pack (4*S N)
      (fullNum N ((MarkedSeats.wire (split N) (baseline N R z) (base N R z)).symm ((rename_ N R z).edges p))).val
      (fullNum N (reverseSeat _ _ _ (positions (NativeLayout.place N) (core N) p))).val (physicalSign N (change_ N p)):=by
  dsimp only;rw [shared_edge]
  let i:=(xId N p).val
  have a:=native_hidden N R z (change_ N p)
  have n:=congrArg Fin.val (same_ N p)
  have l:=(congrArg (hiddenValue N) n).symm.trans a.1
  have sign_:=(congrArg (polarityValue N) n).symm.trans a.2
  have r:=(native_exposed N p).trans (PermissionBareSegmentAddress.agree N _)
  change JoinedSeats.pack (4*S N) (hiddenValue N i) (PermissionBarePortLookup.result (ExposedFile.physical N true) i) (polarityValue N i)=_
  rw [show hiddenValue N i=_ from l,show polarityValue N i=_ from sign_,show PermissionBarePortLookup.result (ExposedFile.physical N true) i=_ from r];rfl

end Paper7.DNNF.Explicit.CanonicalHost.CommonRows
#print axioms Paper7.DNNF.Explicit.CanonicalHost.CommonRows.both
