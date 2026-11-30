import Paper7.OrdinaryMenuCoordinates
import Paper7.OrdinaryMenuAcquisition
import Paper7.OrdinaryMenuIndependentBox
import Paper7.OrdinaryMenuMinimum

/-! All addresses range over one fixed signed ordinary host and its one
fixed batch placement. A coordinate specifies its actual ring-linear
projection and source value, not an arbitrary pair of equal residues. -/
noncomputable section
namespace Paper7.OrdinaryMenuReceiver
open NativeNetwork NativePackets NativeCauchy SourceFilling SourceHost ModeLabels SelectedRows FinitePrecision
open scoped Classical BigOperators
variable {U V R:Type} [CommRing R] [Fintype U] [Fintype V] {a r h:ℕ}
  (own:U×Bool→V) (l:V→SourceSeats.Word a r) (c:U→SourceSeats.Word a r)
  (T:Bool→OrdinaryMenu.Tensors own R) (ha:0<a)
  (fit:∀u v,adjust (oldLoad own l c u v)≤SourceSeats.height a (OrdinaryMenu.baselineQuarter a h))
  (al:TruncatedProbeMenu.Base→+*R)
local notation "M" => mass_ (a:=a) (r:=r) (h:=h)
local notation "C" => child own l c T ha fit
local notation "D" => completed own l c T ha fit

inductive Coordinate : (w:ℕ)→(Bool→Word w)→ℕ→Prop
  | group (i:Fin a) (t:Word (a+1)) (on:Active i.val t) {k:ℕ} (β:addr (r:=r) (h:=h) i k)
      (g:Fin r) (z:R) {w:ℕ} (φ:R→+Word w):
      Coordinate w (fun b=>φ (C i t z β g b)) (M/(16*r))
  | modes (i:Fin a) (t:Word (a+1)) (on:Active i.val t) (z:R) {k e:ℕ}
      (terms:Finset (Fin e)) (β:Fin e→addr (r:=r) (h:=h) i k) (gs:Finset (Fin r)) (someGroup:gs.Nonempty)
      {w:ℕ} (φ:R→+Word w):
      Coordinate w (fun b=>φ (∑j∈terms,∏g∈gs,C i t z (β j) g b)) (gs.card*(M/(16*r)))
  | probe (i:Fin a) (t:Word (a+1)) (on:Active i.val t) (z:R) {w:ℕ} (φ:R→+Word w):
      Coordinate w (fun b=>φ (D t z b)) (M/16)
  | jet (i:Fin a) (t:Word (a+1)) (on:Active i.val t) {N q:ℕ} (points:Fin N→R)
      (j:Fin q) {w:ℕ} (φ:R→+Word w):
      Coordinate w (fun b=>φ (NativeProbes.retain points (fun v=>D t (points v) b) q j)) (M/16)

variable {own l c T ha fit}
include al in
theorem Coordinate.agreement (pr:0<r) {w val floor_}
    (q:Coordinate own l c T ha fit w val floor_):AgreeAt floor_ val:=by
  cases q with
  | group i t on β g z φ=>exact child_coordinates own l c T ha fit i t z al on β g φ
  | modes i t on z terms β gs _ φ=>exact mode_coordinates own l c T ha fit i t z al on terms β gs φ
  | probe i t on z φ=>exact probe_coordinates own l c T ha fit i t z al on pr φ
  | jet i t on points j φ=>exact jet_coordinates own l c T ha fit i t al on pr points j φ

theorem Coordinate.base_floor (pr:0<r) {w val floor_}
    (q:Coordinate own l c T ha fit w val floor_):M/(16*r)≤floor_:=by
  cases q with
  | group=>rfl
  | modes _ _ _ _ _ _ gs ne _=>exact Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr ne)
  | probe | jet=>exact Nat.div_le_div_left (Nat.le_mul_of_pos_right 16 pr) (by decide)

variable {I A:Type} {width:I→ℕ} {values:(i:I)→Bool→Word (width i)} {sizes:I→ℕ}
  (real:∀i,Coordinate own l c T ha fit (width i) (values i) (sizes i)) {cap:ℕ}
  (observer:Receiver width values A cap)
include al real in
theorem original_path (pr:0<r) {initial tr out next_ result} (zero:observer.Run false initial tr out)
    (one:observer.Run true initial next_ result) (answers:out≠result) (b:ℕ) (bound:∀i,b≤sizes i):
    ∃s∈tr,∃path∈(observer.view s).paths,b<(observer.view s).k+path.sum ∧ b+1-cap≤path.sum:=
  observer.charged zero one answers b (fun i k wide p=>(real i).agreement al pr k wide (p.trans (bound i)))

include al real in
theorem transcripts (pr:0<r) {initial tr out next_ result} (zero:observer.Run false initial tr out)
    (one:observer.Run true initial next_ result) (b:ℕ) (bound:∀i,b≤sizes i)
    (allowed:∀s∈tr,(observer.view s).k+(observer.view s).loss≤b):tr=next_ ∧ out=result:=
  observer.low_only zero one b (fun i k wide p=>(real i).agreement al pr k wide (p.trans (bound i))) allowed

end Paper7.OrdinaryMenuReceiver
#print axioms Paper7.OrdinaryMenuReceiver.transcripts
#print axioms Paper7.OrdinaryMenuReceiver.original_path
