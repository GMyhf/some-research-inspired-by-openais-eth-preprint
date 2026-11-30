import Paper7.OrdinaryMenuOrderedMainSource
import Paper7.OrdinaryMenuOrderedPrinted
import Mathlib.Data.ZMod.Basic

/-! Charge the actual original MAIN printer: one jet for each correction
and mixed-radix measurement record, at the original Taylor order. The
terminal correctness used by the price theorem is proved by the actual
incidence source. The constants and eventual range are unchanged. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedMainPrice
open DefinitionalCNF CNFCloning OrdinaryPermissions CopyCuts
open OrdinaryMenuCore.Padded OrderedExtents OrderedMain OrderedJoint
open SourceUnions HeavyWords RouteBias Filter
open scoped Classical BigOperators Topology
attribute [local irreducible] OrderedExtents.Input.F
  GlobalParityCompleteHost.base GlobalParityCompleteHost.form
  GlobalParityFinalIncidences.indexed
local instance (p : OrderedExtents.Input) : Nonempty (Fin p.k) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies p.N)

variable (p : OrderedExtents.Input) {k : ℕ} (fixed : Fin k→Bool)
  (w : OrderedPrices.Witness p fixed)
  (bins : OrderedScope.BinCapacity p fixed w.sites w.groups)
  (ports : OrderedScope.PortCapacity p fixed w.sites w.groups)
  (lo width : ℕ)
  (interval : lo+width≤(OrderedScope.bounded p fixed w.sites w.groups bins ports).Q)

def records := Fintype.card
  (OrderedMainSource.PhysicalIndex p fixed w.sites w.groups bins ports lo width interval)

abbrev length := OrderedMainSource.J p fixed w.sites w.groups bins ports width

def cost := records p fixed w bins ports lo width interval * length p fixed w bins ports width

def terms (i : Fin (records p fixed w bins ports lo width interval)) :
    OwnedReadout.Jet (OrderedMain.owner p fixed w.sites w.groups) ℚ
      (length p fixed w bins ports width) :=
  OrderedMainSource.entry p fixed w.sites w.groups bins ports lo width
    (OrderedMainSource.physicalOrder p fixed w.sites w.groups bins ports lo width interval
      ((Fintype.equivFin
        (OrderedMainSource.PhysicalIndex p fixed w.sites w.groups bins ports lo width interval)).symm i))

theorem sum_actual (x : Port p.N p.k→Bool) :
    (OrderedCount.answer p fixed x:ℚ)=
      ∑i,OwnedReadout.jetValue (OrderedMain.owner p fixed w.sites w.groups)
        (terms p fixed w bins ports lo width interval i) x := by
  rw [OrderedMainSource.physical_sum p fixed w.sites w.groups bins ports lo width interval]
  exact (Equiv.sum_comp
    (Fintype.equivFin
      (OrderedMainSource.PhysicalIndex p fixed w.sites w.groups bins ports lo width interval)).symm
    (fun i=>OwnedReadout.jetValue (OrderedMain.owner p fixed w.sites w.groups)
      (OrderedMainSource.entry p fixed w.sites w.groups bins ports lo width
        (OrderedMainSource.physicalOrder p fixed w.sites w.groups bins ports lo width interval i)) x)).symm

theorem price :
    1≤(cost p fixed w bins ports lo width interval:ℚ)/
      (2:ℚ)^TwoSchedule.margin (p.N/6) (3840*(mainCoordinates (names p k)-1+1)) ∧
      2^logarithmicMargin p.N≤cost p fixed w bins ports lo width interval := by
  let J : Fin (records p fixed w bins ports lo width interval)→ℕ :=
    fun _=>length p fixed w bins ports width
  let D : Fin 0→OwnedReadout.Scalar (appendixOwner p) ℚ := Fin.elim0
  let out (x : Port p.N p.k→Bool) : ℤ := OrderedCount.answer p fixed x
  have exactSum (x : Port p.N p.k→Bool) :
      (Int.castRingHom ℚ) (out x)=
        (∑i,OwnedReadout.scalarValue (appendixOwner p) (D i) x)+
        ∑j,OwnedReadout.jetValue (OrderedMain.owner p fixed w.sites w.groups)
          (terms p fixed w bins ports lo width interval j) x := by
    simpa [out] using sum_actual p fixed w bins ports lo width interval x
  have accurate (x : Port p.N p.k→Bool) :
      (Int.castRingHom (ZMod 2)) (out x)=(OrderedCount.answer p fixed x:ZMod 2) := by
    simp [out]
  have lower:=OrderedPrices.parity p fixed w J D
    (terms p fixed w bins ports lo width interval)
    (Int.castRingHom ℚ) (Int.castRingHom (ZMod 2)) Int.cast_injective
    out (by decide : (2:ZMod 2)=0) exactSum accurate
  constructor
  · simpa [OwnedReadout.price,J,cost,Finset.sum_const,nsmul_eq_mul,
      Nat.cast_mul,mul_one_div,div_eq_mul_inv,mul_assoc] using lower.1
  · simpa [J,cost] using lower.2

theorem original : ∃n₀ : ℕ,∀p : OrderedExtents.Input,n₀≤p.N→
    ∃(w : OrderedPrices.Witness p (OrderedPrinted.signs p))
      (bins : OrderedScope.BinCapacity p (OrderedPrinted.signs p) w.sites w.groups)
      (ports : OrderedScope.PortCapacity p (OrderedPrinted.signs p) w.sites w.groups),
      ∀(lo width : ℕ)
        (interval : lo+width≤(OrderedScope.bounded p (OrderedPrinted.signs p)
          w.sites w.groups bins ports).Q),
        2^logarithmicMargin p.N≤cost p (OrderedPrinted.signs p) w bins ports lo width interval := by
  obtain ⟨m₀,witness⟩:=OrderedPrinted.joint_source
  obtain ⟨b₀,ready⟩:=OrderedScope.eventually_ready
  refine ⟨max m₀ b₀,?_⟩
  intro p enough
  obtain ⟨w⟩:=witness p (by omega)
  obtain ⟨sites,groups,bins,ports⟩:=ready p (by omega)
    (OrderedPrinted.additional p).n (OrderedPrinted.signs p)
  have bins' : OrderedScope.BinCapacity p (OrderedPrinted.signs p) w.sites w.groups := bins
  have ports' : OrderedScope.PortCapacity p (OrderedPrinted.signs p) w.sites w.groups := ports
  exact ⟨w,bins',ports',fun lo width interval=>
    (price p (OrderedPrinted.signs p) w bins' ports' lo width interval).2⟩

theorem real_rate : ∃n₀ : ℕ,∀p : OrderedExtents.Input,n₀≤p.N→
    ∃(w : OrderedPrices.Witness p (OrderedPrinted.signs p))
      (bins : OrderedScope.BinCapacity p (OrderedPrinted.signs p) w.sites w.groups)
      (ports : OrderedScope.PortCapacity p (OrderedPrinted.signs p) w.sites w.groups),
      ∀(lo width : ℕ)
        (interval : lo+width≤(OrderedScope.bounded p (OrderedPrinted.signs p)
          w.sites w.groups bins ports).Q),
        (2:ℝ)^((p.N:ℝ)/(96337920000*Real.sqrt (Real.logb 2 p.N)))≤
          cost p (OrderedPrinted.signs p) w bins ports lo width interval := by
  obtain ⟨m₀,source⟩:=original
  obtain ⟨l₀,rate⟩:=OrderedPrices.explicit_rate
  refine ⟨max m₀ l₀,?_⟩
  intro p enough
  obtain ⟨w,bins,ports,lower⟩:=source p (by omega)
  exact ⟨w,bins,ports,fun lo width interval=>rate p.N (by omega) _ (lower lo width interval)⟩

end Paper7.OrdinaryMenuPublic.OrderedMainPrice
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainPrice.sum_actual
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainPrice.price
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainPrice.original
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainPrice.real_rate
