import Paper7.DNNFExplicitNativeCanonicalHost

/-! A single dense component numbering is shared by the two whole
layouts. Exposing reserved rows precede its free-segment units. On
the hiding side all positive baseline pads precede the signed batch. -/
noncomputable section
set_option maxHeartbeats 850000
namespace Paper7.DNNF.Explicit.CanonicalHost
open NativeLayout SourceSeats ExposureSeats MarkerHost
variable (N:ℕ) [NeZero N]

def freeCount:=PermissionExposedCompactRank.rank (freeFlags N) (segCount N)
def nExposure:=wires N*3+freeCount N*2
def nHidden:=pads N+NativeMarker.componentSize (a N) (h N)

def exposedNum:ExposureSeats.Units (NativeLayout.place N)≃Fin (nExposure N):=
  (Equiv.sumCongr (((wireId N).prodCongr (Equiv.refl _)).trans finProdFinEquiv)
    (((freeIndex N).prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv

def hiddenNum:(regular N⊕marker N)≃Fin (nHidden N):=
  (Equiv.sumCongr (Equiv.refl _) (NativeMarker.componentNum (a N) (h N))).trans finSumFinEquiv

theorem source_total:nExposure N=nHidden N:=by
  classical
  let E:=Wire N×Bool
  let U:=ExposureSeats.Units (NativeLayout.place N)
  let z:Variable N→Bool:=fun _=>false
  let e:(E⊕(U×Bool))≃((E⊕(regular N×Bool))⊕(marker N×Bool)):=
    (positions (NativeLayout.place N) (core N)).trans (MarkedSeats.wire (split N) (baseline N ℤ z) (base N ℤ z))
  let source:(E⊕(Fin (nExposure N)×Bool))≃(E⊕(U×Bool)):=
    Equiv.sumCongr (Equiv.refl E) ((exposedNum N).symm.prodCongr (Equiv.refl Bool))
  let group:((E⊕(regular N×Bool))⊕(marker N×Bool))≃(E⊕((regular N⊕marker N)×Bool)):=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl E) NativeRename.spread.symm)
  let dest:=(Equiv.sumCongr (Equiv.refl E) ((hiddenNum N).prodCongr (Equiv.refl Bool)))
  have same:=Fintype.card_congr (source.trans (e.trans (group.trans dest)))
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at same
  omega

def shared:ExposureSeats.Units (NativeLayout.place N)≃ regular N⊕marker N:=
  ((exposedNum N).trans (finCongr (source_total N))).trans (hiddenNum N).symm

theorem special_number (w:Wire N) (p:Fin 3):
    (exposedNum N (.inl (w,p))).val=3*(wireId N w).val+p.val:=by
  change p.val+3*(wireId N w).val=_;omega

theorem free_number (w:Vacant (NativeLayout.place N)) (p:Fin 2):
    (exposedNum N (.inr (w,p))).val=3*wires N+2*PermissionExposedCompactRank.rank (freeFlags N) (segmentID _ _ w.val).val+p.val:=by
  change wires N*3+(p.val+2*PermissionExposedCompactRank.rank (freeFlags N) (segmentID _ _ w.val).val)=_;omega

theorem common_number (u:ExposureSeats.Units (NativeLayout.place N)):(hiddenNum N (shared N u)).val=(exposedNum N u).val:=by
  change (hiddenNum N ((hiddenNum N).symm _)).val=_;rw [Equiv.apply_symm_apply];rfl

def signs:=NativeRename.transportedSign (shared N) (MarkerHost.polarity (K:=MarkedSeats.blocks (a N) 64 (h N)) (a:=a N))
theorem standard_sign (p:regular N):signs N ((shared N).symm (.inl p))=true:=by
  unfold signs NativeRename.transportedSign;rw [Equiv.apply_symm_apply];rfl
theorem marker_sign (key:NativeMarker.Key (MarkedSeats.blocks (a N) 64 (h N)) (a N)):
    signs N ((shared N).symm (.inr (NativeMarker.unitKey.symm key)))=decide (MarkerBatch.dot key.2.2.1 key.2.2.2=0):=by
  unfold signs NativeRename.transportedSign;rw [Equiv.apply_symm_apply];exact NativeMarker.sign key

end Paper7.DNNF.Explicit.CanonicalHost
#print axioms Paper7.DNNF.Explicit.CanonicalHost.common_number
#print axioms Paper7.DNNF.Explicit.CanonicalHost.marker_sign
