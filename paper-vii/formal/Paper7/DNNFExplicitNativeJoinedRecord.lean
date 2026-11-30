import Paper7.DNNFExplicitNativeJoinedSeats

/-! A single compact, decodable record joins the two physical
addresses and the sign of their common component. No separator or
exponentially large address word is needed at run time. -/
namespace Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats
open NativeLayout WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareVacantProgram PermissionBarePhysicalField PermissionBarePortLookup

def pack (n h p s:ℕ):=(h*n+p)*2+s
theorem reverse (n h p s:ℕ) (hp:p<n) (hs:s<2):
    let r:=pack n h p s
    r/2/n=h ∧ r/2%n=p ∧ r%2=s:=by
  have a:=PermissionBareSegmentAddress.divide_pair (h*n+p) 2 s hs
  have b:=PermissionBareSegmentAddress.divide_pair h n p hp
  exact ⟨(congrArg (·/n) a.1).trans b.1,(congrArg (·%n) a.1).trans b.2,a.2⟩
theorem bounded (n h p s:ℕ) (hh:h<n) (hp:p<n) (hs:s<2):pack n h p s<(n*n)*2:=by
  have step:h*n+p<n*n:=calc
    _ < h*n+n:=Nat.add_lt_add_left hp _
    _ = (h+1)*n:=(Nat.succ_mul ..).symm
    _ ≤ n*n:=Nat.mul_le_mul_right n hh
  unfold pack;omega

def record:PermissionBarePhysicalField.Field 8:=(((hide.mul (input rows_.up)).add expose).mul (PermissionBareExposureField.literal 2)).add sign
def capT:Term 7:=(rows_.times rows_).times (.constant 2)
def bitsT:Term 7:=((Term.constant 2).times widthT).plus (.constant 1)
def charge (N:ℕ):=2*addressBits N+1
noncomputable def output (N:ℕ) [NeZero N] (i:ℕ):=pack (4*S N) (hiddenValue N i)
  (PermissionBarePortLookup.result (ExposedFile.physical N true) i) (polarityValue N i)

variable (N:ℕ) [NeZero N] (z:Variable N→Bool)
theorem sizes_:
    rows_.eval (values N z)=4*S N ∧ capT.eval (values N z)=(4*S N*(4*S N))*2 ∧ bitsT.eval (values N z)=charge N:=by
  let v:=values N z;obtain ⟨_,_,_,s,_,_,w⟩:=measured N z
  have n:rows_.eval v=4*S N:=by rw [rows_,Term.times_value,show n₀.eval v=S N from s];rfl
  refine ⟨n,?_,?_⟩
  · rw [capT,Term.times_value,Term.times_value,show rows_.eval (values N z)=4*S N from n];rfl
  · change ((Term.constant 2).times widthT).eval v+1=_;rw [Term.times_value,show widthT.eval v=addressBits N from w];rfl

theorem evaluated (i:ℕ) (hi:i<4*S N):
    Exact record (extend (values N z) i) (state N z) (top.eval (values N z)) (output N i):=by
  obtain ⟨hide_,sign_⟩:=hidden_signed N z i hi
  have e:=exposed N z i hi
  have h:rows_.up.eval (extend (values N z) i)=4*S N:=(Term.lifted ..).trans (sizes_ N z).1
  have m:Exact (input rows_.up) (extend (values N z) i) (state N z) (top.eval (values N z)) (4*S N):=h ▸ entered _ _ _ _
  exact (((hide_.times m).plus e).times (PermissionBareExposureField.lit 2 _ _ _)).plus sign_

omit z in
theorem sides_fit (i:ℕ) (live:i<4*S N):hiddenValue N i<4*S N ∧ polarityValue N i<2:=by
  by_cases old:i<2*S N
  · rw [hiddenValue,polarityValue,if_pos old,if_pos old];refine ⟨?_,by decide⟩
    let e:=(edgeIndex N).symm ⟨i,old⟩
    have eq:i=(edgeIndex N e).val:=(congrArg Fin.val ((edgeIndex N).apply_symm_apply ⟨i,old⟩)).symm
    have exactRank:halfSerial N i=(halfID N (seats N e)).val:=(congrArg (halfSerial N) eq).trans (serial N e)
    rw [exactRank,←expanded];exact (fullNum N _).isLt
  · have good:i-2*S N<2*S N:=by omega
    rw [hiddenValue,polarityValue,if_neg old,if_neg old,markerValues,dif_pos good]
    refine ⟨(fullNum N _).isLt,?_⟩
    have any (b:Bool):b.toNat<2:=by cases b <;>decide
    exact any _

theorem fits (i:ℕ) (live:i<4*S N):output N i<capT.eval (values N z) ∧ output N i<2^bitsT.eval (values N z):=by
  have p:=exposed N z i live
  have exp_:PermissionBarePortLookup.result (ExposedFile.physical N true) i<4*S N:=p.1.trans_eq ((Term.lifted ..).trans (sizes_ N z).1)
  obtain ⟨l,s⟩:=sides_fit N i live
  have strict:=bounded (4*S N) _ _ _ l exp_ s
  have narrow:=field_fits N
  have power:(4*S N)*(4*S N)*2≤2^charge N:=by
    rw [charge,pow_succ,show 2*addressBits N=addressBits N+addressBits N from two_mul _,pow_add]
    exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul narrow.le narrow.le)
  exact ⟨strict.trans_eq (sizes_ N z).2.1.symm,(strict.trans_le power).trans_eq (congrArg (2^·) (sizes_ N z).2.2.symm)⟩

end Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats
#print axioms Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats.evaluated
