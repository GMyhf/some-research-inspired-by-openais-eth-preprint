import Paper7.OrdinaryMenuOrderedMainReadout
import Paper7.OrdinaryMenuMainScanSum

/-! The actual MAIN measurement tuple, including its representative search
and its second pass over the original rows, is a single owned jet. Both
its alphabet size and the number of visited rows are the original scanner
quantities. No private assignment is promoted to an additional query. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedMainScan
open DefinitionalCNF CNFCloning OrdinaryPermissions CopyCuts SourceFormula
open OrdinaryMenuCore.Padded OrderedExtents OrderedMain
open MainUniform MainLayout MainGroups MainUniform.ScanLayout MainMeasurements MainScan
open scoped Classical BigOperators Polynomial
attribute [local irreducible] OrderedExtents.Input.F
local instance (p : OrderedExtents.Input) : Nonempty (Fin p.k) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies p.N)

variable (p : OrderedExtents.Input) {k : ℕ} (fixed : Fin k→Bool)
  (sites : 0<(ids p.F fixed).n) (groups : 0<mainGroups (names p k))
  (bins : OrderedScope.BinCapacity p fixed sites groups)
  (ports : OrderedScope.PortCapacity p fixed sites groups)
variable (lo width : ℕ) (points : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).Q→ℚ) (t : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).Q)
variable {L : Type} [Field L] [Algebra ℚ L]

abbrev Tags (lo width : ℕ) (t : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).Q) :=
  (g : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).r)→Fin ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t).count g)→
    MainMeasurements.Bounded (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t).D

def jet {J : ℕ} (read : Fin J→L) (weight : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V→Bool→L)
    (E B : Finset (Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V)) (y : Tags p fixed sites groups bins ports lo width t) :
    OwnedReadout.Jet (OrderedMain.owner p fixed sites groups) L J :=
  MainScanReadout.jet (OrderedMain.owner p fixed sites groups) t ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).order
    (MainMeasurements.measure ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).C ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).D ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).norm) (MainGroups.fixed (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t) E)
    (fun g z=>OrderedMainReadout.localGroup p fixed sites groups bins ports
      lo width points t weight B z g) read y

theorem factors_eq (weight : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V→Bool→L)
    (B : Finset (Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V)) (x : Port p.N p.k→Bool) :
    MainScanReadout.factors (OrderedMain.owner p fixed sites groups) t
      (fun g z=>OrderedMainReadout.localGroup p fixed sites groups bins ports
        lo width points t weight B z g) x=
      groupValue (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t) (ScanLayout.rows (OrderedScope.bounded p fixed sites groups bins ports) lo width points) (points t)
        (OrderedMainReadout.formula p fixed sites groups bins ports x) weight B := by
  funext g z
  exact OrderedMainReadout.reads_group p fixed sites groups bins ports
    lo width points t weight B z g x

theorem actual_tuple {J : ℕ} (read : Fin J→L) (weight : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V→Bool→L)
    (E B : Finset (Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V)) (y : Tags p fixed sites groups bins ports lo width t)
    (x : Port p.N p.k→Bool) :
    OwnedReadout.jetValue (OrderedMain.owner p fixed sites groups)
      (jet p fixed sites groups bins ports lo width points t read weight E B y) x=
      JetEntrances.read read
        (tupleScan ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).order (MainMeasurements.measure ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).C ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).D ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).norm)
          (MainGroups.fixed (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t) E)
          (groupValue (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t) (ScanLayout.rows (OrderedScope.bounded p fixed sites groups bins ports) lo width points) (points t)
            (OrderedMainReadout.formula p fixed sites groups bins ports x) weight B) y).1 := by
  have same:=MainScanReadout.actual_tuple (OrderedMain.owner p fixed sites groups) t
    ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).order (MainMeasurements.measure ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).C ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).D ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).norm)
    (MainGroups.fixed (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t) E)
    (fun g z=>OrderedMainReadout.localGroup p fixed sites groups bins ports
      lo width points t weight B z g) read y x
  exact same.trans (congrArg
    (fun (f : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).r→layoutBits (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)→Polynomial L) =>JetEntrances.read read
      (tupleScan ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).order (MainMeasurements.measure ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).C ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).D ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).norm)
        (MainGroups.fixed (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t) E) f y).1)
    (factors_eq p fixed sites groups bins ports lo width points t weight B x))

theorem complete_scan {J : ℕ} (read : Fin J→L) (weight : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V→Bool→L)
    (E B : Finset (Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V)) (x : Port p.N p.k→Bool) :
    (∑y : Tags p fixed sites groups bins ports lo width t,
      OwnedReadout.jetValue (OrderedMain.owner p fixed sites groups)
        (jet p fixed sites groups bins ports lo width points t read weight E B y) x)=
      JetEntrances.read read
        (MainGroups.scan (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t) (ScanLayout.rows (OrderedScope.bounded p fixed sites groups bins ports) lo width points) (points t)
          (OrderedMainReadout.formula p fixed sites groups bins ports x) weight E B) := by
  have same:=MainScanReadout.sum_actual (OrderedMain.owner p fixed sites groups) t
    ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).order (MainMeasurements.measure ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).C ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).D ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).norm)
    (MainGroups.fixed (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t) E)
    (fun g z=>OrderedMainReadout.localGroup p fixed sites groups bins ports
      lo width points t weight B z g) read x
  exact same.trans (congrArg
    (fun (f : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).r→layoutBits (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)→Polynomial L) =>JetEntrances.read read
      (∑y : Tags p fixed sites groups bins ports lo width t,
        (tupleScan ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).order (MainMeasurements.measure ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).C ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).D ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).norm)
          (MainGroups.fixed (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t) E) f y).1))
    (factors_eq p fixed sites groups bins ports lo width points t weight B x))

theorem measurement_count :
    Fintype.card (Tags p fixed sites groups bins ports lo width t)=
      (2*((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).D+1)^(((OrderedScope.bounded p fixed sites groups bins ports)).r*(((OrderedScope.bounded p fixed sites groups bins ports)).copies*
        binomialTail ((OrderedScope.bounded p fixed sites groups bins ports)).Q ((OrderedScope.bounded p fixed sites groups bins ports)).r lo width)) := by
  rw [MainMeasurements.measurement_card]
  exact congrArg (fun exponent : ℕ =>
    (2*(ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t).D+1)^exponent)
    (ScanLayout.dimensions (OrderedScope.bounded p fixed sites groups bins ports) lo width t).1

theorem visited_rows (weight : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V→Bool→L)
    (E B : Finset (Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V)) (x : Port p.N p.k→Bool) :
    (∑y : Tags p fixed sites groups bins ports lo width t,
      (tupleScan ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).order (MainMeasurements.measure ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).C ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).D ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).norm)
        (MainGroups.fixed (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t) E)
        (groupValue (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t) (ScanLayout.rows (OrderedScope.bounded p fixed sites groups bins ports) lo width points) (points t)
          (OrderedMainReadout.formula p fixed sites groups bins ports x) weight B) y).2)≤
      (2*((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).D+1)^(∑g,((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).count g)*
        (2*∑g,2^(((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).size g)) := by
  simpa only [Fintype.card_fin] using MainMeasurements.vector_visits
    ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).C ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).D ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).norm ((ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)).order (MainGroups.fixed (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t) E)
    (groupValue (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t) (ScanLayout.rows (OrderedScope.bounded p fixed sites groups bins ports) lo width points) (points t)
      (OrderedMainReadout.formula p fixed sites groups bins ports x) weight B)

end Paper7.OrdinaryMenuPublic.OrderedMainScan
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainScan.factors_eq
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainScan.actual_tuple
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainScan.complete_scan
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainScan.measurement_count
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainScan.visited_rows
