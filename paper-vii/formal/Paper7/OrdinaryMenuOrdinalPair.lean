import Paper7.OrdinaryMenuOrdinalObservations
import Paper7.OrdinaryMenuBoxOriginal
import Paper7.OrdinaryMenuFair

/-! Joint receivers for two sign inputs on one numbered geometry. Each
address specifies its own actual ring, additive coordinate, width and
physical menu entry. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Observations.PhysicalPair
open SourceSeats SourceFilling SourceHost FinitePrecision OrdinaryMenuReceiver MeasureTheory
open scoped Classical
variable {a h : ℕ} {U V P I : Type} [Fintype U] [Fintype V] (own : U×Bool→V)
  (l : V→SourceSeats.Word a 64) (c : U→SourceSeats.Word a 64) (ports : Order U) (ha : 0<a)
  (fit : ∀u v,adjust (oldLoad own l c u v)≤height a (OrdinaryMenu.baselineQuarter a h))
  (A : P→Type) [∀p,CommRing (A p)] (T : (p:P)→Bool→OrdinaryMenu.Tensors own (A p))
  (q : I→(p:P)×Read a h (A p))
def words (i : I) (b : Bool) : FinitePrecision.Word (q i).2.width :=
  (q i).2.coordinate (value own l c ports ha fit (T (q i).1 b) (q i).2.item)
local notation "W" => words own l c ports ha fit A T q
variable (base : ∀p,TruncatedProbeMenu.Base→+*A p)
include base in
theorem agree (i : I) : AgreeAt (power (q i).2.item) (W i) :=
  coordinate_agree (q i).2.coordinate _ (fun b=>divides own l c ports ha fit (T (q i).1 b) (base _) _)

theorem floor (i : I) : mass a h/(16*64)≤power (q i).2.item := by
  cases (q i).2.item with
  | group => rfl
  | products _ _ _ _ _ _ g present => exact Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr present)
  | probe | jet => exact Nat.div_le_div_left (by decide : 16≤16*64) (by decide)

variable {b : ℕ} (paid : ∀i,b≤power (q i).2.item)
include base paid in
private theorem shared (i : I) : AgreeAt b (W i) :=
  fun k wk small=>agree own l c ports ha fit A T q base i k wk (small.trans (paid i))

include base paid in
theorem path {State : Type} {cap : ℕ} (D : Receiver (fun i=>(q i).2.width) W State cap)
    {start t₀ t₁ out answer} (left : D.Run false start t₀ out) (right : D.Run true start t₁ answer)
    (different : out≠answer) :
    ∃s∈t₀,∃p∈(D.view s).paths,b<(D.view s).k+p.sum ∧ b+1-cap≤p.sum :=
  D.charged left right different b (shared own l c ports ha fit A T q base paid)

include base paid in
theorem box [Fintype I] [DecidableEq I] {u d : ℕ} {ps : List (List ℕ)}
    {out : Box (fun i=>2^(q i).2.width)→FinitePrecision.Word u}
    (gate : ProfileGate (fun i=>2^(q i).2.width) ps u out) (one : 1≤u)
    (different : narrow one (out (fun i=>asPoint (W i false)))≠narrow one (out (fun i=>asPoint (W i true))))
    (pos : 0<b) (dep : 0<d) (limit : ∀s∈ps,s.length≤d) :
    ∃s∈ps,b≤depthOfSchedule s ∧ ∃v∈s,2^(b/d+(if b%d=0 then 0 else 1))-1≤v := by
  apply full_box_peak gate (fun i=>asPoint (W i false)) (fun i=>asPoint (W i true)) _ one different pos dep limit
  intro i
  exact modular (shared own l c ports ha fit A T q base paid i)

include base paid in
theorem fair {State Ω : Type} {cap : ℕ} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω→Receiver (fun i=>(q i).2.width) W State cap) (start : Ω→State)
    (result : Ω→Bool→Bool) (tr : Ω→Bool→List State)
    (run_ : ∀x e,(D x).Run e (start x) (tr x e) (result x e))
    (limited : ∀x s,s∈tr x false→((D x).view s).k+((D x).view s).loss≤b) :
    (∫x,(correct (result x false) false+correct (result x true) true)/2 ∂μ)=1/2 :=
  OrdinaryMenuReceiver.fair D start result tr run_ b (shared own l c ports ha fit A T q base paid) limited μ

end Paper7.OrdinaryMenuPublic.Observations.PhysicalPair
#print axioms Paper7.OrdinaryMenuPublic.Observations.PhysicalPair.path
#print axioms Paper7.OrdinaryMenuPublic.Observations.PhysicalPair.box
#print axioms Paper7.OrdinaryMenuPublic.Observations.PhysicalPair.fair
