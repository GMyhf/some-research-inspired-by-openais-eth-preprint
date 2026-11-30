import Paper7.NormalBarrierOwnedLocals
import Paper7.AlgebraSubdivision
import Paper7.FinitePrecisionOrdinaryMenu

/-! The weighted entries are placed only in the original host, before
its fixed ordinary unit padding. The same names, incidence, seats and
labels work for every public weight vector. All true child and probe
values retain the original linear divisibility thresholds. -/
noncomputable section
namespace Paper7.NormalBarrier.OwnedLocals
open NativeNetwork NativePackets SourceHost SourceSeats SourceFilling
open scoped BigOperators Classical
set_option maxHeartbeats 1300000
variable {E S R : Type} [Fintype E] [Fintype S] [DecidableEq S] [CommRing R] {w : ℕ}

def Model.incidence (H : Model E S w) (e : E×Bool) := H.endpt e.1 e.2
def Model.tensor (H : Model E S w) (z : Fin w→R) : OrdinaryMenu.Tensors H.incidence R :=
  fun s ps=>entry H z s (fun e b h=>ps ⟨(e,b),h⟩)

theorem subdivided (H : Model E S w) (z : Fin w→R) :
    contraction (subdivide H.incidence (H.tensor z))=contract H z :=
  (SourceHost.subdivision H.incidence (H.tensor z)).trans rfl

variable {a h : ℕ} (H : Model E S w) (l : S→Word a 64) (c : E→Word a 64)
  (ha : 0<a)
  (fit : ∀u v,adjust (oldLoad H.incidence l c u v)≤height a (OrdinaryMenu.baselineQuarter a h))

abbrev padded (z : Fin w→R) := OrdinaryMenu.graph (h:=h) H.incidence l c (H.tensor z)
abbrev layout (z : Fin w→R) := OrdinaryMenu.layout H.incidence l c (H.tensor z) ha fit

theorem padded_root (z : Fin w→R) : contraction (padded (h:=h) H l c z)=contract H z :=
  (OrdinaryMenu.original_count (h:=h) H.incidence l c (H.tensor z)).trans (subdivided H z)

omit ha fit in
theorem same_physical_names (z z' : Fin w→R) :
    HEq (padded (h:=h) H l c z).left (padded (h:=h) H l c z').left ∧
    HEq (padded (h:=h) H l c z).right (padded (h:=h) H l c z').right := ⟨HEq.rfl,HEq.rfl⟩

theorem same_template (z z' : Fin w→R) :
    (layout H l c ha fit z).P=(layout H l c ha fit z').P := rfl

theorem all_children {n : ℕ} (z : Fin w→R) (i : Fin a)
    (t : FinitePrecision.Word (a+1)) (ζ : R) (base : TruncatedProbeMenu.Base→+*R)
    (active : ModeLabels.Active i.val t)
    (β : SelectedRows.Address (SourceSeats.symbols (r:=64) (b:=2*OrdinaryMenu.baselineQuarter a h) i) i.val n)
    (g : Fin 64) :
    (2:R)^(wires (layout H l c ha fit z).P/(16*64))∣contraction
      (SelectedRecurrence.childNet (SourceSeats.symbols i) i.isLt t ζ
        (layout H l c ha fit z)
        (OrdinaryMenu.owners H.incidence l c (H.tensor z) ha fit i) β g) :=
  OrdinaryMenu.first_level H.incidence l c (H.tensor z) ha fit i t ζ base active β g

theorem every_probe (z : Fin w→R) (i : Fin a)
    (t : FinitePrecision.Word (a+1)) (ζ : R) (base : TruncatedProbeMenu.Base→+*R)
    (active : ModeLabels.Active i.val t) :
    (2:R)^(wires (layout H l c ha fit z).P/16)∣deformation (layout H l c ha fit z).P
      (leftValue (layout H l c ha fit z)) (rightValue (layout H l c ha fit z))
      (weights (layout H l c ha fit z).P t ζ) :=
  OrdinaryMenu.full_chart H.incidence l c (H.tensor z) ha fit (by decide) i t ζ base active

end Paper7.NormalBarrier.OwnedLocals
#print axioms Paper7.NormalBarrier.OwnedLocals.same_template
#print axioms Paper7.NormalBarrier.OwnedLocals.all_children
#print axioms Paper7.NormalBarrier.OwnedLocals.every_probe
