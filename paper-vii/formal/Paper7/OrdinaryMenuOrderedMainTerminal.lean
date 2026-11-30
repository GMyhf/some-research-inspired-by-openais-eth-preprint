import Paper7.OrdinaryMenuOrderedMainReadout
import Paper7.MainUniformIncidenceValue
import Paper7.MainCNFFactors
import Paper7.OrdinaryMenuMainIncidenceSemantics
import Paper7.OrdinaryMenuMainIncidenceFactors

/-! The actual MAIN incidence printer counts the same chronological
ordinary formula. Its occurrence fiber is identified with the original
clause slots, and its Boolean assignments use the exact variable-name
equivalence. All deletion and Hermite terms are those of the existing
printer. The required Taylor order is obtained by integer division. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedMainTerminal
open DefinitionalCNF CNFCloning OrdinaryPermissions CopyCuts SourceFormula
open OrdinaryMenuCore.Padded OrderedExtents OrderedMain
open MainUniform MainLayout MainGroups MainUniform.ScanLayout
open MainUniform.MarkedIncidence Postfix
open scoped Classical BigOperators Polynomial
attribute [local irreducible] OrderedExtents.Input.F
  GlobalParityCompleteHost.base GlobalParityCompleteHost.form
  GlobalParityFinalIncidences.indexed
local instance (p : OrderedExtents.Input) : Nonempty (Fin p.k) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies p.N)

variable (p : OrderedExtents.Input) {k : ℕ} (fixed : Fin k→Bool)
  (sites : 0<(ids p.F fixed).n) (groups : 0<mainGroups (names p k))
variable (bins : OrderedScope.BinCapacity p fixed sites groups)
  (ports : OrderedScope.PortCapacity p fixed sites groups)

def fiber (f : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).F) :
    Occ (OrderedScope.bounded p fixed sites groups bins ports) f≃Fin (host p.F fixed)[f].length :=
  MainIncidenceSemantics.fiber (host p.F fixed) (ids p.F fixed).name f

theorem position (f : Fin (host p.F fixed).length)
    (i : {i : Fin (ids p.F fixed).n // ((ids p.F fixed).name i).1=f}) :
    (ids p.F fixed).name i.val=
      (⟨f,MainIncidenceSemantics.fiber (host p.F fixed) (ids p.F fixed).name f i⟩ :
        Position (host p.F fixed)) :=
  MainIncidenceSemantics.position (host p.F fixed) (ids p.F fixed).name f i

def assignments : Finset (Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V)≃
    (Fin p.n⊕Fin k→Bool) :=
  MainIncidenceSemantics.assignments (vars (k:=k) (OrderedMain.variableOrder p)).name

theorem assignment_value (A : Finset (Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V)) (v : Fin p.n⊕Fin k) :
    assignments p fixed sites groups bins ports A v=
      decide ((vars (k:=k) (OrderedMain.variableOrder p)).name.symm v∈A) := rfl

def order (width : ℕ) := ((OrderedScope.bounded p fixed sites groups bins ports)).I*width/((OrderedScope.bounded p fixed sites groups bins ports)).Q

theorem capacity (width : ℕ) : ((OrderedScope.bounded p fixed sites groups bins ports)).I*width<((OrderedScope.bounded p fixed sites groups bins ports)).Q*(order p fixed sites groups bins ports width+1) := by
  have rem:=Nat.mod_lt (((OrderedScope.bounded p fixed sites groups bins ports)).I*width) ((OrderedScope.bounded p fixed sites groups bins ports)).nodes
  have split:=Nat.div_add_mod (((OrderedScope.bounded p fixed sites groups bins ports)).I*width) ((OrderedScope.bounded p fixed sites groups bins ports)).Q
  unfold order
  nlinarith

def source (lo width : ℕ) (interval : lo+width≤((OrderedScope.bounded p fixed sites groups bins ports)).Q) (x : Port p.N p.k→Bool) :
    MarkedIncidence.Source where
  c:=(OrderedScope.bounded p fixed sites groups bins ports)
  m:=0
  lo:=lo
  k:=width
  q:=order p fixed sites groups bins ports width
  sign:=OrderedMainReadout.signs p fixed sites groups bins ports x
  pin:=fun _ _=>none
  interval:=interval

theorem original_factor (lo width : ℕ) (interval : lo+width≤((OrderedScope.bounded p fixed sites groups bins ports)).Q)
    (x : Port p.N p.k→Bool) {L : Type} [Field L] [Algebra ℚ L] (f : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).F) :
    (source p fixed sites groups bins ports lo width interval x).d.formula (S:=L) f=
      OrderedMainReadout.formula (L:=L) p fixed sites groups bins ports x f := by
  unfold OrderedMainReadout.formula
  exact MainIncidenceFactors.formula (source p fixed sites groups bins ports lo width interval x) f

theorem clause_hits (x : Port p.N p.k→Bool) (A : Finset (Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V)) (f : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).F) :
    (∃i : Occ (OrderedScope.bounded p fixed sites groups bins ports) f,decide (((OrderedScope.bounded p fixed sites groups bins ports)).var i.val∈A)=
      OrderedMainReadout.signs p fixed sites groups bins ports x i.val) ↔
    NativeSigns.satisfied (host p.F fixed) (OrderedLocal.signs p fixed x) f
      (fun i=>assignments p fixed sites groups bins ports A (owner (host p.F fixed) i.val))=true :=
  MainIncidenceSemantics.clause_hits (host p.F fixed) (ids p.F fixed).name
    (vars (k:=k) (OrderedMain.variableOrder p)).name (OrderedLocal.signs p fixed x) A f

theorem holds (lo width : ℕ) (interval : lo+width≤((OrderedScope.bounded p fixed sites groups bins ports)).Q) (x : Port p.N p.k→Bool)
    (A : Finset (Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V)) :
    (source p fixed sites groups bins ports lo width interval x).holds A ↔
      DefinitionalCNF.Holds (OrderedCount.formula p fixed x)
        (assignments p fixed sites groups bins ports A) := by
  have file:=OrdinaryMenuPermission.original_file (host p.F fixed) (OrderedCount.formula p fixed x)
    (OrderedCount.same_incidence p fixed x)
  have h:=NativeSigns.repaint_holds (host p.F fixed) (OrderedLocal.signs p fixed x)
    (assignments p fixed sites groups bins ports A)
  change FixedClause.repaint (host p.F fixed) (OrderedLocal.signs p fixed x)=
    OrderedCount.formula p fixed x at file
  rw [file] at h
  apply Iff.trans ?_ h.symm
  change (∀f : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).F,
    ∃i : Occ (OrderedScope.bounded p fixed sites groups bins ports) f,
      decide (((OrderedScope.bounded p fixed sites groups bins ports)).var i.val∈A)=
        OrderedMainReadout.signs p fixed sites groups bins ports x i.val) ↔ _
  exact forall_congr' (clause_hits p fixed sites groups bins ports x A)

def models (lo width : ℕ) (interval : lo+width≤((OrderedScope.bounded p fixed sites groups bins ports)).Q) (x : Port p.N p.k→Bool) :
    {A : Finset (Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V) // (source p fixed sites groups bins ports lo width interval x).holds A}≃
      OrdinaryMenuThreshold.Model (OrderedCount.formula p fixed x) :=
  (assignments p fixed sites groups bins ports).subtypeEquiv
    (holds p fixed sites groups bins ports lo width interval x)

theorem count (lo width : ℕ) (interval : lo+width≤((OrderedScope.bounded p fixed sites groups bins ports)).Q) (x : Port p.N p.k→Bool)
    {L : Type} [CommRing L] [Algebra ℚ L] (inputs : ℕ→L) :
    (source p fixed sites groups bins ports lo width interval x).count inputs=
      (OrderedCount.answer p fixed x:L) := by
  let s:=source p fixed sites groups bins ports lo width interval x
  have markers (v : Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V) (b : Bool) : s.primary inputs v b=1 := rfl
  have value : s.count inputs=(Fintype.card {A : Finset (Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V) // s.holds A}:L) :=
    MainIncidenceSemantics.unweighted_count s inputs markers
  rw [value]
  have equal : Fintype.card {A : Finset (Fin ((OrderedScope.bounded p fixed sites groups bins ports)).V) // s.holds A}=OrderedCount.answer p fixed x := by
    rw [OrderedCount.answer,Nat.card_eq_fintype_card]
    exact Fintype.card_congr (models p fixed sites groups bins ports lo width interval x)
  rw [equal]

theorem coefficient (lo width : ℕ) (interval : lo+width≤((OrderedScope.bounded p fixed sites groups bins ports)).Q) (x : Port p.N p.k→Bool)
    {L : Type} [CommRing L] [Algebra ℚ L] (inputs : ℕ→L) :
    let s:=source p fixed sites groups bins ports lo width interval x
    (MainUniform.JetCompilation.meaning s.W inputs s.term_).coeff s.q=(OrderedCount.answer p fixed x:L) := by
  let s:=source p fixed sites groups bins ports lo width interval x
  exact (s.coefficient inputs (capacity p fixed sites groups bins ports width)).trans
    (count p fixed sites groups bins ports lo width interval x inputs)

end Paper7.OrdinaryMenuPublic.OrderedMainTerminal
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainTerminal.position
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainTerminal.capacity
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainTerminal.holds
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainTerminal.count
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainTerminal.coefficient
