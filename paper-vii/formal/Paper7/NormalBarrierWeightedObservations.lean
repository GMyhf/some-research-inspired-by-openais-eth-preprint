import Paper7.NormalBarrierWeightedProducts
import Paper7.NormalBarrierHidingCoordinates

/-! A single public low-bit query language contains the real child,
complete-mode-prefix and probe values. Public field weights and points
are part of each adaptive request. The same graph and padding are used
for every source table, and every permitted reply is literally zero. -/
noncomputable section
set_option maxHeartbeats 1300000
namespace Paper7.NormalBarrier.WeightedObservations
open OwnedLocals NativeNetwork NativePackets SourceHost SourceSeats SourceFilling
open scoped BigOperators Classical
variable {E S R J : Type} [Fintype E] [Fintype S] [DecidableEq S]
  [CommRing R] [Algebra TruncatedProbeMenu.Base R] [Fintype J]
  {a h w : ℕ}

structure Point (R : Type) (a w : ℕ) where
  weights : Fin w→R
  level : Fin a
  time : FinitePrecision.Word (a+1)
  value : R
  active : ModeLabels.Active level.val time

abbrev Address (a h : ℕ) (i : Fin a) (n : ℕ) :=
  SelectedRows.Address (SourceSeats.symbols (r:=64) (b:=2*OrdinaryMenu.baselineQuarter a h) i) i.val n

inductive Request (R J : Type) (a h w M : ℕ) where
  | child (q : Point R a w) (n : ℕ) (β : Address a h q.level n) (g : Fin 64)
      (p : ℕ) (low : p≤M/(16*64)) (coordinate : J) (digit : ℕ)
  | modes (q : Point R a w) (n : ℕ) (rows : List (Address a h q.level n))
      (p : ℕ) (low : p≤M/16) (coordinate : J) (digit : ℕ)
  | probe (q : Point R a w) (p : ℕ) (low : p≤M/16) (coordinate : J) (digit : ℕ)

structure Payload (H : Model E S w) where
  table : (s:S)→Fingerprint.Local H.endpt s→(Fin (H.hidden s)→Bool)→Bool
def Payload.model {H : Model E S w} (d : Payload H) : Model E S w := {H with table:=d.table}

variable (H : Model E S w) (l : S→Word a 64) (c : E→Word a 64) (ha : 0<a)
  (fit : ∀u v,adjust (oldLoad H.incidence l c u v)≤height a (OrdinaryMenu.baselineQuarter a h))

def edgeCount : ℕ := wires (layout H l c ha fit (fun _=> (0:R))).P

def read (B : Module.Basis J TruncatedProbeMenu.Base R)
    (q : Request R J a h w (edgeCount (R:=R) H l c ha fit)) (d : Payload H) : Bool :=
  match q with
  | .child x _n β g p _ j digit=>
      HidingCoordinates.bit B p (contraction
        (SelectedRecurrence.childNet (SourceSeats.symbols x.level) x.level.isLt x.time x.value
          (layout d.model l c ha fit x.weights)
          (OrdinaryMenu.owners d.model.incidence l c (d.model.tensor x.weights) ha fit x.level) β g)) j digit
  | .modes x _n rows p _ j digit=>
      HidingCoordinates.bit B p (∑u : Fin rows.length,∏g : Fin 64,contraction
        (SelectedRecurrence.childNet (SourceSeats.symbols x.level) x.level.isLt x.time x.value
          (layout d.model l c ha fit x.weights)
          (OrdinaryMenu.owners d.model.incidence l c (d.model.tensor x.weights) ha fit x.level) (rows.get u) g)) j digit
  | .probe x p _ j digit=>
      HidingCoordinates.bit B p (deformation (layout d.model l c ha fit x.weights).P
        (leftValue (layout d.model l c ha fit x.weights)) (rightValue (layout d.model l c ha fit x.weights))
        (weights (layout d.model l c ha fit x.weights).P x.time x.value)) j digit

theorem zero (B : Module.Basis J TruncatedProbeMenu.Base R)
    (q : Request R J a h w (edgeCount (R:=R) H l c ha fit)) (d : Payload H) :
    read H l c ha fit B q d=false := by
  cases q with
  | child x _n β g p low j digit=>
      exact HidingCoordinates.bit_zero B
        (all_children d.model l c ha fit x.weights x.level x.time x.value
          (algebraMap TruncatedProbeMenu.Base R) x.active β g) low j digit
  | modes x _n rows p low j digit=>
      exact HidingCoordinates.bit_zero B
        (mode_sums d.model l c ha fit x.weights x.level x.time x.value
          (algebraMap TruncatedProbeMenu.Base R) x.active Finset.univ rows.get) low j digit
  | probe x p low j digit=>
      exact HidingCoordinates.bit_zero B
        (every_probe d.model l c ha fit x.weights x.level x.time x.value
          (algebraMap TruncatedProbeMenu.Base R) x.active) low j digit

theorem adaptive (B : Module.Basis J TruncatedProbeMenu.Base R)
    (program : Adaptive.Algorithm (Request R J a h w (edgeCount (R:=R) H l c ha fit)) Bool)
    (x y : Payload H) :
    Adaptive.evaluate (read H l c ha fit B) x program=Adaptive.evaluate (read H l c ha fit B) y program ∧
    Adaptive.path (read H l c ha fit B) x program=Adaptive.path (read H l c ha fit B) y program :=
  ⟨HidingCoordinates.adaptive_zero _ (zero H l c ha fit B) program x y,
    HidingCoordinates.adaptive_path _ (zero H l c ha fit B) program x y⟩

end Paper7.NormalBarrier.WeightedObservations
#print axioms Paper7.NormalBarrier.WeightedObservations.zero
#print axioms Paper7.NormalBarrier.WeightedObservations.adaptive
