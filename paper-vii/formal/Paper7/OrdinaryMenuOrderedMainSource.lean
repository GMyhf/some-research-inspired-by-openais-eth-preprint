import Paper7.OrdinaryMenuOrderedMainScan
import Paper7.OrdinaryMenuOrderedMainTerminal
import Paper7.OrdinaryMenuMainNodeReadout

/-! Every actual correction and mixed-radix measurement word of the MAIN
printer supplies exactly one owned jet. The common Hermite row recovers
the ordinary count. All signs vary on the original fixed incidence file;
neither the public record order nor its Taylor length depends on them. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedMainSource
open DefinitionalCNF CNFCloning OrdinaryPermissions CopyCuts SourceFormula
open OrdinaryMenuCore.Padded OrderedExtents OrderedMain
open MainUniform MainLayout MainGroups MainUniform.ScanLayout MainMeasurements MainScan
open scoped Classical BigOperators Polynomial
attribute [local irreducible] OrderedExtents.Input.F
  GlobalParityCompleteHost.base GlobalParityCompleteHost.form
  GlobalParityFinalIncidences.indexed
local instance (p : OrderedExtents.Input) : Nonempty (Fin p.k) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies p.N)

variable (p : OrderedExtents.Input) {k : ℕ} (fixed : Fin k→Bool)
  (sites : 0<(ids p.F fixed).n) (groups : 0<mainGroups (names p k))
  (bins : OrderedScope.BinCapacity p fixed sites groups)
  (ports : OrderedScope.PortCapacity p fixed sites groups)
variable (lo width : ℕ) (interval : lo+width≤((OrderedScope.bounded p fixed sites groups bins ports)).Q)

abbrev J := OrderedMainTerminal.order p fixed sites groups bins ports width+1

def table : Corrections.Table :=
  ⟨((OrderedScope.bounded p fixed sites groups bins ports)).V,OrderedMainTerminal.order p fixed sites groups bins ports width,((OrderedScope.bounded p fixed sites groups bins ports)).variable_pos⟩

abbrev Index := Σt : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).Q,
  Σ_ : Fin (table p fixed sites groups bins ports width).C,
    OrderedMainScan.Tags p fixed sites groups bins ports lo width t

theorem point_injective : Function.Injective (MainLayout.node (Q:=((OrderedScope.bounded p fixed sites groups bins ports)).Q)) := by
  intro i j h
  apply Fin.ext
  change (i.val:ℚ)+1=(j.val:ℚ)+1 at h
  have equal : (i.val:ℚ)=(j.val:ℚ) := add_right_cancel h
  exact_mod_cast equal

def hermite (t : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).Q) : Fin (J p fixed sites groups bins ports width)→ℚ :=
  MainHermite.weight MainLayout.node (point_injective p fixed sites groups bins ports)
    (J p fixed sites groups bins ports width) t

variable {L : Type} [Field L] [Algebra ℚ L]

def entry (i : Index p fixed sites groups bins ports lo width) :
    OwnedReadout.Jet (OrderedMain.owner p fixed sites groups) L
      (J p fixed sites groups bins ports width) :=
  let pair:=(table p fixed sites groups bins ports width).atRank i.2.1
  OrderedMainScan.jet p fixed sites groups bins ports lo width MainLayout.node i.1
    (fun j=>algebraMap ℚ L (hermite p fixed sites groups bins ports width i.1 j)*(-1:L)^pair.D.card)
    (fun _ _=>1) pair.E pair.T i.2.2

theorem node_sum (t : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).Q) (x : Port p.N p.k→Bool) :
    (∑i : Fin (table p fixed sites groups bins ports width).C,
      ∑y : OrderedMainScan.Tags p fixed sites groups bins ports lo width t,
        OwnedReadout.jetValue (OrderedMain.owner p fixed sites groups)
          (entry (L:=L) p fixed sites groups bins ports lo width ⟨t,i,y⟩) x)=
      ∑j : Fin (J p fixed sites groups bins ports width),
        algebraMap ℚ L (hermite p fixed sites groups bins ports width t j)*
          MainReconstruction.readJet (J p fixed sites groups bins ports width) j
            (MainReconstruction.node (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)
              (OrderedMainTerminal.order p fixed sites groups bins ports width)
              (ScanLayout.rows (OrderedScope.bounded p fixed sites groups bins ports) lo width MainLayout.node) (MainLayout.node t)
              (OrderedMainReadout.formula p fixed sites groups bins ports x) (fun _ _=>1)) := by
  simp only [entry,OrderedMainScan.complete_scan,Corrections.Query.T]
  rw [Corrections.Table.sum (table p fixed sites groups bins ports width)
    (fun E D=>JetEntrances.read
      (fun j=>algebraMap ℚ L (hermite p fixed sites groups bins ports width t j)*(-1:L)^D.card)
      (MainGroups.scan (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)
        (ScanLayout.rows (OrderedScope.bounded p fixed sites groups bins ports) lo width MainLayout.node)
        (MainLayout.node t) (OrderedMainReadout.formula p fixed sites groups bins ports x)
        (fun _ _=>1) E (E\D)))]
  exact (MainNodeReadout.weighted (ScanLayout.layout (OrderedScope.bounded p fixed sites groups bins ports) lo width t)
    (OrderedMainTerminal.order p fixed sites groups bins ports width)
    (ScanLayout.rows (OrderedScope.bounded p fixed sites groups bins ports) lo width MainLayout.node) (MainLayout.node t)
    (ScanLayout.valid (OrderedScope.bounded p fixed sites groups bins ports) lo width MainLayout.node (fun t=>by simp [MainLayout.node];positivity) t)
    (OrderedMainReadout.formula p fixed sites groups bins ports x) (fun _ _=>1)
    (fun j=>algebraMap ℚ L (hermite p fixed sites groups bins ports width t j))).symm

include interval in
theorem sum_actual (x : Port p.N p.k→Bool) :
    (OrderedCount.answer p fixed x:L)=
      ∑i : Index p fixed sites groups bins ports lo width,
        OwnedReadout.jetValue (OrderedMain.owner p fixed sites groups)
          (entry p fixed sites groups bins ports lo width i) x := by
  let s:=OrderedMainTerminal.source p fixed sites groups bins ports lo width interval x
  have weights : s.d.weight (fun _=>(0:L))=fun _ _=>1 := by
    funext v bit
    exact s.mark_value (fun _=>0) v bit
  have degree : (whole (OrderedMainReadout.formula (L:=L) p fixed sites groups bins ports x)).totalDegree≤
      ((OrderedScope.bounded p fixed sites groups bins ports)).I := s.degree
  have capacity:=OrderedMainTerminal.capacity p fixed sites groups bins ports width
  have reconstruction:=ScanLayout.reconstruct (OrderedScope.bounded p fixed sites groups bins ports) lo width
    (OrderedMainTerminal.order p fixed sites groups bins ports width) MainLayout.node
    (point_injective p fixed sites groups bins ports)
    (fun t=>by simp [MainLayout.node];positivity)
    (OrderedMainReadout.formula (L:=L) p fixed sites groups bins ports x) (fun _ _=>1)
    ((Nat.mul_le_mul_right width degree).trans_lt capacity)
  have count :
      (∑A,mark (fun _ _=>(1:L)) A*
        MvPolynomial.eval (fun i : Σf,Occ (OrderedScope.bounded p fixed sites groups bins ports) f=>MainDifferences.point A (((OrderedScope.bounded p fixed sites groups bins ports)).var i.2.val))
          (whole (OrderedMainReadout.formula p fixed sites groups bins ports x)))=
        (OrderedCount.answer p fixed x:L) := by
    have h:=s.boolean_sum (fun _=>(0:L))
    rw [weights] at h
    exact h.trans (OrderedMainTerminal.count p fixed sites groups bins ports lo width interval x (fun _=>0))
  rw [←count,reconstruction,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Fintype.sum_sigma]
  exact (node_sum p fixed sites groups bins ports lo width t x).symm

theorem term_value (x : Port p.N p.k→Bool) (inputs : ℕ→L) :
    let s:=OrderedMainTerminal.source p fixed sites groups bins ports lo width interval x
    (MainUniform.JetCompilation.meaning s.W inputs s.term_).coeff s.q=
      ∑i : Index p fixed sites groups bins ports lo width,
        OwnedReadout.jetValue (OrderedMain.owner p fixed sites groups)
          (entry p fixed sites groups bins ports lo width i) x :=
  (OrderedMainTerminal.coefficient p fixed sites groups bins ports lo width interval x inputs).trans
    (sum_actual p fixed sites groups bins ports lo width interval x)

abbrev publicSource :=
  OrderedMainTerminal.source p fixed sites groups bins ports lo width interval (fun _=>false)

abbrev PhysicalIndex := Σt : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).Q,
  Σi : Fin (table p fixed sites groups bins ports width).C,
    Fin (((publicSource p fixed sites groups bins ports lo width interval).node t).scan i).base.total

def physicalOrder : PhysicalIndex p fixed sites groups bins ports lo width interval≃
    Index p fixed sites groups bins ports lo width :=
  Equiv.sigmaCongrRight (fun t=>Equiv.sigmaCongrRight (fun i=>
    (((publicSource p fixed sites groups bins ports lo width interval).node t).scan i).base.m.order))

theorem actual_tag (i : PhysicalIndex p fixed sites groups bins ports lo width interval) :
    (physicalOrder p fixed sites groups bins ports lo width interval i).2.2=
      ((((publicSource p fixed sites groups bins ports lo width interval).node i.1).scan i.2.1).query i.2.2).tag := rfl

theorem physical_sum (x : Port p.N p.k→Bool) :
    (OrderedCount.answer p fixed x:L)=
      ∑i : PhysicalIndex p fixed sites groups bins ports lo width interval,
        OwnedReadout.jetValue (OrderedMain.owner p fixed sites groups)
          (entry p fixed sites groups bins ports lo width
            (physicalOrder p fixed sites groups bins ports lo width interval i)) x := by
  exact (sum_actual p fixed sites groups bins ports lo width interval x).trans
    ((physicalOrder p fixed sites groups bins ports lo width interval).sum_comp
      (fun i=>OwnedReadout.jetValue (OrderedMain.owner p fixed sites groups)
        (entry p fixed sites groups bins ports lo width i) x)).symm

end Paper7.OrdinaryMenuPublic.OrderedMainSource
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainSource.node_sum
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainSource.sum_actual
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainSource.term_value
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainSource.physicalOrder
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainSource.actual_tag
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainSource.physical_sum
