import Paper7.DNNFExplicitNativeMarkerAddress
import Paper7.DNNFExplicitNativeExposedFile
import Paper7.PermissionBareFieldChoice

/-! Both directions and the transported sign are computed at the
same common component/side number. The first-half physical stride
is expanded before it enters the shared table. -/
namespace Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats
open NativeLayout NativeSeatWords WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBarePhysicalField PermissionBareVacantProgram PermissionBarePortLookup
open PermissionBarePortSource PermissionBareExposureField PermissionBareRecordState
open PermissionExposedFirstFit

def half_:PermissionBarePhysicalField.Field 8:=⟨n₁.up,HalfFields.predicate⟩
def widened (R:Term d) (x:PermissionBarePhysicalField.Field d):PermissionBarePhysicalField.Field d:=
  let H:=input (R.plus R);let D:=(PermissionBareExposureField.literal 4).mul (input R)
  ((x.quot H).mul D).add (x.rem H)
def point:=MarkerFields.unpack (input ((index (k:=7)).minus n₁.up)) bins.up slots.up
def hide:PermissionBarePhysicalField.Field 8:=choose index n₁.up (widened slots.up half_) (MarkerFields.address bins.up slots.up point)
def sign:PermissionBarePhysicalField.Field 8:=choose index n₁.up (PermissionBareExposureField.literal 1) (MarkerFields.polarity_ bins.up point)
def expose:PermissionBarePhysicalField.Field 8:=⟨rows_.up,allPorts true⟩

noncomputable def markerValues (N j:ℕ):ℕ×ℕ:=if h:j<2*S N then
  let u:=(MarkerPoint.idx N).symm ⟨j,h⟩
  ((fullNum N (MarkerPoint.place N u)).val,(MarkerHost.polarity u.1).toNat) else (0,0)
noncomputable def hiddenValue (N:ℕ) [NeZero N] (j:ℕ):=if j<2*S N then expand (2*NativeLayout.capacity N) (4*NativeLayout.capacity N)
    (halfSerial N j) else (markerValues N (j-2*S N)).1
noncomputable def polarityValue (N j:ℕ):=if j<2*S N then 1 else (markerValues N (j-2*S N)).2

theorem raised (R:Term d) (x:PermissionBarePhysicalField.Field d) (v:Fin d→ℕ) (m:ℤ→Bool) (cut H n:ℕ)
    (known:Exact x v m cut n) (height:R.eval v=H) (pos:0<H):
    Exact (widened R x) v m cut (expand (2*H) (4*H) n):=by
  have p:Exact (input (R.plus R)) v m cut (2*H):=by
    have at_:(R.plus R).eval v=2*H:=by change R.eval v+R.eval v=2*H;rw [height];omega
    exact at_ ▸ entered _ v m cut
  have r:Exact (input R) v m cut H:=height ▸ entered R v m cut
  exact ((known.div p (by omega)).times ((lit 4 v m cut).times r)).plus (known.mod p (by omega))

variable (N:ℕ) [NeZero N] (z:Variable N→Bool)
theorem hidden_signed (j:ℕ) (live:j<4*S N):
    Exact hide (extend (values N z) j) (state N z) (top.eval (values N z)) (hiddenValue N j) ∧
      Exact sign (extend (values N z) j) (state N z) (top.eval (values N z)) (polarityValue N j):=by
  let v:=values N z;let m:=state N z;let e:=extend v j;let cut:=top.eval v
  obtain ⟨_,q,r,_,two,_,_⟩:=measured N z
  have at_:index.eval e=j:=index_value ..
  have mid:n₁.up.eval e=2*S N:=(Term.lifted ..).trans two
  have R:slots.up.eval e=NativeLayout.capacity N:=(Term.lifted ..).trans r
  by_cases old:j<2*S N
  · have h:Exact half_ e m cut (halfSerial N j):=⟨(fits_serial N j old).trans_eq mid.symm,
      fun y=>HalfFields.unique_ N z j y old⟩
    have less:index.eval e<n₁.up.eval e:=by rwa [at_,mid]
    rw [hiddenValue,polarityValue,if_pos old,if_pos old]
    exact ⟨choose_left _ _ _ _ e m cut _ less (raised slots.up half_ e m cut _ _ h R (NativeLayout.positive N)),
      choose_left _ _ _ _ e m cut _ less (lit 1 e m cut)⟩
  · have small:j-2*S N<2*S N:=by omega
    let u:marker N×Bool:=(MarkerPoint.idx N).symm ⟨j-2*S N,small⟩
    obtain ⟨p,hit⟩:=MarkerPoint.covered u
    have num:(MarkerPoint.idx N (MarkerPoint.wire p)).val=j-2*S N:=by rw [hit];exact congrArg Fin.val ((MarkerPoint.idx N).apply_symm_apply _)
    have idx_:Exact (input (index.minus n₁.up)) e m cut (MarkerPoint.idx N (MarkerPoint.wire p)).val:=by
      rw [num];have ix:(index.minus n₁.up).eval e=j-2*S N:=by change index.eval e-n₁.up.eval e=_;rw [at_,mid]
      exact ix ▸ entered _ _ _ _
    have data_:=MarkerFields.row bins.up slots.up _ e m cut N p idx_ ((Term.lifted ..).trans q) R
    have more:n₁.up.eval e ≤ index.eval e:=by rw [mid,at_];omega
    have vals:markerValues N (j-2*S N)=((fullNum N (MarkerPoint.place N u)).val,(MarkerHost.polarity u.1).toNat):=by
      rw [markerValues,dif_pos small]
    rw [hit] at data_
    rw [hiddenValue,polarityValue,if_neg old,if_neg old,vals]
    exact ⟨choose_right _ _ _ _ e m cut _ more data_.1,choose_right _ _ _ _ e m cut _ more data_.2⟩

theorem exposed (j:ℕ) (live:j<4*S N):
    Exact expose (extend (values N z) j) (state N z) (top.eval (values N z))
      (PermissionBarePortLookup.result (ExposedFile.physical N true) j):=by
  let f:=ExposedFile.physical N true;let v:=values N z;let m:=state N z;let cut:=top.eval v
  obtain ⟨k,q,r,n,_,_,_⟩:=measured N z
  have before:j<PermissionBarePortNumber.total (wires N) (freeCount N):=live.trans_eq (ExposedFile.full_length N).symm
  have cap:rows_.up.eval (extend v j)=4*S N:=by rw [Term.lifted,rows_,Term.times_value,show n₀.eval v=S N from n];rfl
  have B:PermissionBarePortLookup.result f j<4*S N:=by
    rw [PermissionBarePortLookup.result,dif_pos before]
    exact (fullNum N _).isLt
  have free:regularCount.eval v=freeCount N:=by
    change n₀.eval v-((Term.constant 2).times count).eval v=_
    rw [Term.times_value,show n₀.eval v=S N from n,show count.eval v=wires N from k,free_count];rfl
  refine ⟨B.trans_eq cap.symm,?_⟩
  intro y;exact located true v m cut (wires N) (freeCount N) j y f k free before
    (indexed true v m _ _ k q r (wireId N).symm _ (core N) (freeIndex N).symm (loaded N z).1 (fitsOld N)
      (ExposedFile.old_source N) (ExposedFile.free_source N))

end Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats
#print axioms Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats.hidden_signed
