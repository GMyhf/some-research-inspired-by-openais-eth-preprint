import Paper7.OrdinaryMenuSupported
import Paper7.OrdinaryMenuPermissionTables
/-! Box legality is needed on all independent coordinates. Only the two
genuine permission instances are used to test the receiver's output.
The finite width bound also records the double-logarithmic depth bound in its
linear-host form, with all integer floors and explicit scale constants. -/
noncomputable section
namespace Paper7.OrdinaryMenuReceiver
open FinitePrecision NativeNetwork NativeCauchy SourceFilling SourceHost ModeLabels SourceFormula
open OrdinaryMenuPermission PermanentEncoding HCSwitch
open scoped Classical BigOperators
theorem modular {w b:ℕ} {val:Bool→Word w} (h:AgreeAt b val):(val false).val≡(val true).val [MOD 2^b]:=by
  rcases le_total b w with p|p
  · have eq_:=h b p le_rfl
    rw [EffectivePrecision.narrow_val,EffectivePrecision.narrow_val] at eq_
    exact (ZMod.natCast_eq_natCast_iff ..).mp eq_
  · have eq_:=h w le_rfl p
    rw [EffectivePrecision.narrow_val,EffectivePrecision.narrow_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at eq_
    rw [eq_]
def asPoint {w:ℕ}(z:Word w):Fin (2^w):=⟨z.val,ZMod.val_lt z⟩
variable {U V R:Type} [CommRing R] [Fintype U] [Fintype V] {a r h:ℕ}
  {own:U×Bool→V} {l:V→SourceSeats.Word a r} {c:U→SourceSeats.Word a r}
  {T:Bool→OrdinaryMenu.Tensors own R} {ha:0<a}
  {fit:∀i j,adjust (oldLoad own l c i j)≤SourceSeats.height a (OrdinaryMenu.baselineQuarter a h)}
  (al:TruncatedProbeMenu.Base→+*R)
variable {I:Type} [Fintype I] [DecidableEq I] {width:I→ℕ} {values:(i:I)→Bool→Word (width i)}
  {floor_:I→ℕ} (original:∀i,Coordinate own l c T ha fit (width i) (values i) (floor_ i))
  {w b d:ℕ} {paths:List (List ℕ)} {out:Box (fun i=>2^(width i))→Word w}
  (gate:ProfileGate (fun i=>2^(width i)) paths w out) (one:1≤w)
  (opposite_:narrow one (out (fun i=>asPoint (values i false)))≠narrow one (out (fun i=>asPoint (values i true))))
  (pr:0<r) (received:∀i,b≤floor_ i) (pos:0<b) (dep:0<d) (limit:∀s∈paths,s.length≤d)
include original al gate one opposite_ pr received pos dep limit in
theorem menu_box:∃s∈paths,b≤depthOfSchedule s ∧ ∃v∈s,2^(b/d+(if b%d=0 then 0 else 1))-1≤v:=by
  apply full_box_peak gate (fun i=>asPoint (values i false)) (fun i=>asPoint (values i true)) _ one opposite_ pos dep limit
  intro i;exact ((modular ((original i).agreement al pr)).of_dvd (pow_dvd_pow 2 (received i)))

theorem explicit_rate {s M r d C A a:ℕ} (pa:0<A) (K:0<d) (size:s≤A*M)
    (height:d≤C*Nat.clog 2 (Nat.clog 2 s))
    (peak:2^((M/(16*r))/d+(if (M/(16*r))%d=0 then 0 else 1))-1≤a):
    2^(s/(A*(16*r)*(C*Nat.clog 2 (Nat.clog 2 s))))-1≤a:=by
  have sd:s/A≤M:=(Nat.div_le_div_right size).trans_eq (Nat.mul_div_cancel_left _ pa)
  have lb:s/(A*(16*r))≤M/(16*r):=by rw [←Nat.div_div_eq_div_mul];exact Nat.div_le_div_right sd
  have e:s/(A*(16*r)*(C*Nat.clog 2 (Nat.clog 2 s)))≤(M/(16*r))/d:=by
    rw [←Nat.div_div_eq_div_mul]
    exact (Nat.div_le_div_left height K).trans (Nat.div_le_div_right lb)
  exact (Nat.sub_le_sub_right (Nat.pow_le_pow_right (show 0<2 by decide) (e.trans (Nat.le_add_right ..))) _).trans peak
end Paper7.OrdinaryMenuReceiver
#print axioms Paper7.OrdinaryMenuReceiver.menu_box
#print axioms Paper7.OrdinaryMenuReceiver.explicit_rate
