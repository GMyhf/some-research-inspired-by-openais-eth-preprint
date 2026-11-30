import Paper7.OrdinaryMenuPath
import Paper7.FinitePrecisionOrdinaryMenu
/-! The group, mode and probe equations hold in their source rings.
An additive public basis-coordinate map sends a genuine factor 2^b
to zero in every physically available low word of width at most b. -/
noncomputable section
namespace Paper7.OrdinaryMenuReceiver
open FinitePrecision
variable {R:Type} [CommRing R] {w b:ℕ}
theorem coordinate_zero (φ:R→+Word w) (x:R) (hx:(2:R)^b∣x) {k:ℕ} (fit:k≤w) (small:k≤b):
    narrow fit (φ x)=0:=by
  obtain ⟨y,hy⟩:=hx
  have rep:(2:R)^b*y=(2^b:ℕ)•y:=by simp [nsmul_eq_mul]
  rw [hy,rep,map_nsmul,map_nsmul,nsmul_eq_mul]
  have scale:((2^b:ℕ):Word k)=0:=(ZMod.natCast_eq_zero_iff ..).mpr (Nat.pow_dvd_pow 2 small)
  rw [scale,zero_mul]

theorem coordinate_agree (φ:R→+Word w) (x:Bool→R) (div:∀z,(2:R)^b∣x z):AgreeAt b (fun z=>φ (x z)):=by
  intro k fit small;rw [coordinate_zero φ _ (div false) fit small,coordinate_zero φ _ (div true) fit small]

open NativePackets NativeNetwork NativeCauchy SourceSeats SourceHost SourceFilling ModeLabels Finset
open scoped BigOperators
variable {U V:Type} [Fintype U] [Fintype V] {a r h:ℕ} (own:U×Bool→V) (l:V→SourceSeats.Word a r) (c:U→SourceSeats.Word a r)
  (T:Bool→OrdinaryMenu.Tensors own R) (ha:0<a)
  (fit:∀u v,adjust (oldLoad own l c u v)≤height a (OrdinaryMenu.baselineQuarter a h))
  (i:Fin a) (t:FinitePrecision.Word (a+1)) (z:R) (al:TruncatedProbeMenu.Base→+*R) (ac:ModeLabels.Active i.val t)
local notation "F" => fun b=>OrdinaryMenu.layout own l c (T b) ha fit
local notation "O" => fun b=>OrdinaryMenu.owners own l c (T b) ha fit i
abbrev addr (n:ℕ):=SelectedRows.Address (symbols (r:=r) (b:=2*OrdinaryMenu.baselineQuarter a h) i) i.val n
def child {n:ℕ} (β:addr (r:=r) (h:=h) i n) (g:Fin r) (b:Bool):R:=
  contraction (SelectedRecurrence.childNet (symbols i) i.isLt t z (F b) (O b) β g)
def completed (b:Bool):R:=deformation (F b).P (leftValue (F b)) (rightValue (F b)) (weights (F b).P t z)
abbrev mass_:ℕ:=wires (full a (pages a r (2*OrdinaryMenu.baselineQuarter a h)))

include al ac in
theorem child_coordinates {n:ℕ} (β:addr (r:=r) (h:=h) i n) (g:Fin r) (φ:R→+FinitePrecision.Word w):
    AgreeAt (mass_ (a:=a) (r:=r) (h:=h)/(16*r)) (fun b=>φ (child own l c T ha fit i t z β g b)):=by
  apply coordinate_agree;intro b;exact OrdinaryMenu.first_level own l c (T b) ha fit i t z al ac β g

include i al ac in
theorem probe_coordinates (rpos:0<r) (φ:R→+FinitePrecision.Word w):
    AgreeAt (mass_ (a:=a) (r:=r) (h:=h)/16) (fun b=>φ (completed own l c T ha fit t z b)):=by
  apply coordinate_agree;intro b;exact OrdinaryMenu.full_chart own l c (T b) ha fit rpos i t z al ac

include al ac in
theorem mode_coordinates {J:Type} {n:ℕ} (modes:Finset J) (addr_:J→addr (r:=r) (h:=h) i n)
    (groups:Finset (Fin r)) (φ:R→+FinitePrecision.Word w):
    AgreeAt (groups.card*(mass_ (a:=a) (r:=r) (h:=h)/(16*r)))
      (fun b=>φ (∑j∈modes,∏g∈groups,child own l c T ha fit i t z (addr_ j) g b)):=by
  apply coordinate_agree;intro b
  apply dvd_sum;intro j _
  rw [show groups.card*(mass_ (a:=a) (r:=r) (h:=h)/(16*r))=∑_g∈groups,(mass_ (a:=a) (r:=r) (h:=h)/(16*r)) by simp]
  rw [←prod_pow_eq_pow_sum];apply prod_dvd_prod_of_dvd;intro g _
  exact OrdinaryMenu.first_level own l c (T b) ha fit i t z al ac (addr_ j) g

include i al ac in
theorem jet_coordinates (rpos:0<r) {N q:ℕ} (points:Fin N→R) (j:Fin q) (φ:R→+FinitePrecision.Word w):
    AgreeAt (mass_ (a:=a) (r:=r) (h:=h)/16) (fun b=>φ (NativeProbes.retain points
      (fun v=>completed own l c T ha fit t (points v) b) q j)):=by
  apply coordinate_agree;intro b
  exact MarkedSeats.jet_power points _ (fun v=>OrdinaryMenu.full_chart own l c (T b) ha fit rpos i t (points v) al ac) q j
end Paper7.OrdinaryMenuReceiver
#print axioms Paper7.OrdinaryMenuReceiver.child_coordinates
#print axioms Paper7.OrdinaryMenuReceiver.mode_coordinates
#print axioms Paper7.OrdinaryMenuReceiver.jet_coordinates
