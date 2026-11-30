import ChronologyFastHeader

/-! Prepare the low-precision, long-jet histogram root using the same physically
printed signed incidence file. E denotes the actual compact edge count. -/
noncomputable section
set_option maxHeartbeats 3000000
namespace Paper7.DiagonalCompose.HistogramFastHeader
open NativeDfsActive NativeDfsActive.Direct NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open ChronologyFastHeader

def width (h : Problem) : Nat := h.g.E+2
def radix (h : Problem) : Nat := h.g.E/2+2
def jets (h : Problem) : Nat := (radix h)^4
abbrev Entry (h : Problem) :=
  (i : Fin (h.g.V+h.g.H)) → List Bool → Nat → FinitePrecision.Word (width h)

/-- Only the evaluation schedule, jet length, precision and row *values* are
changed; the labeled incidences and the descriptor physically queried by a
leaf are the original ones. -/
def table (h : Problem) (entry : Entry h) : Problem :=
  ⟨{h.g with p := width h, ell := jets h},entry⟩

def native (h : Problem) (entry : Entry h) : Problem :=
  withSchedule (table h entry) (max 1 h.g.E) (positiveDegree h)

end Paper7.DiagonalCompose.HistogramFastHeader
