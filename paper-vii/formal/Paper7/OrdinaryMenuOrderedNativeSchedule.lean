import Paper7.OrdinaryMenuOrderedNativeReadout
import Paper7.OrdinaryMenuOrderedCompletion

/-! All physical room hypotheses of the numbered native root are funded
at the original chronological source schedule. The actual scalar record
therefore uses exactly the D owner of the common restriction theorem. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedNativeSchedule
open DefinitionalCNF CNFCloning OrdinaryPermissions SourceFormula SourceHost
open NativeNetwork NativeShadow NativeShadow.Frozen NativePublicFamily NativeMesh
open SourceSeats SourceFilling OrdinaryMenuCore.Padded OrderedExtents OrderedJoint
open scoped Classical BigOperators
attribute [local irreducible] OrderedExtents.Input.F

def arity (p : OrderedExtents.Input) := 2*(depthIndex p+1)
def batches (p : OrderedExtents.Input) := OrdinaryMenu.batches p.level (arity p)
def row (p : OrderedExtents.Input) := NamedD.oldLabel p.F (Order.fin p.n) (places p) (arity p)
def col (p : OrderedExtents.Input) := NamedD.subdivisionLabel p.F (Order.fin p.n) (places p) (arity p)

variable (p : OrderedExtents.Input) (large : 2≤p.N)
  (logs : max 101000000 (SourceSchedule.cutoff 3)≤Nat.clog 2 p.N)

include large logs

theorem actual_arity : OwnedSchedule.arity p.F=arity p :=
  (OrderedCompletion.actual_arity p).trans
    (OrderedJoint.arity p large ((Nat.le_max_left ..).trans logs))

theorem order : 15*arity p+4≤p.level := by
  have low := p.lower_clock large
  have enough : 101000000≤Nat.clog 2 p.N := (Nat.le_max_left ..).trans logs
  unfold arity depthIndex
  omega

theorem capacity : ∀x y,
    adjust (oldLoad (sideOwner p.F) (row p) (col p) x y)≤
      SourceSeats.height (arity p) (OrdinaryMenu.baselineQuarter (arity p) (batches p)) := by
  have fit := OwnedSchedule.capacity p.F (Order.fin p.n) (places p)
    (OrderedD.degrees p) p.ready.2.1
    (show SourceSchedule.cutoff 3≤OwnedSchedule.level p.F by
      rw [OrderedCompletion.actual_level]
      exact ((Nat.le_max_right ..).trans logs).trans (p.lower_clock large))
  rw [actual_arity p large logs,OrderedCompletion.actual_level] at fit
  exact fit

theorem mass : Observations.mass (arity p) (batches p)=PermissionUniversalSchedule.mass p.level :=
  OrdinaryMenu.printed_wires p.level (arity p) (order p large logs) (by unfold arity;omega)

theorem room : depthIndex p+1≤Observations.mass (arity p) (batches p) := by
  rw [mass p large logs]
  have low := p.lower_clock large
  have enough : 101000000≤Nat.clog 2 p.N := (Nat.le_max_left ..).trans logs
  have small : depthIndex p+1≤p.level-2 := by unfold depthIndex;omega
  have power : p.level-2≤2^(p.level-2) := Nat.lt_two_pow_self.le
  change depthIndex p+1≤3*2^(p.level-2)
  omega

variable {S B L : Type} [CommRing S] [CommRing B] [Field L] [Algebra ℚ L]
  [Algebra TruncatedProbeMenu.Base B] {I : Type} [Fintype I]
  (D : NativeShadow.Order S B L) (basis : Module.Basis I TruncatedProbeMenu.Base B)
  (nodes : Points (arity p) (depthIndex p+1) →
    Fin (Observations.mass (arity p) (batches p)*(2^(arity p+1)-1)+1) → S)
  (sep : ∀t,NativeProbes.Separated (nodes t))

abbrev frozen : Frozen S
    (OrderedNativeLocal.graph (h:=batches p) (B:=B) p (row p) (col p)) :=
  OrderedNativeReadout.numbered (h:=batches p) (v:=depthIndex p) (S:=S) (B:=B) p (capacity p large logs) (room p large logs) nodes sep

def scalar (q : ℕ) (t : (frozen (S:=S) (B:=B) p large logs nodes sep).Point)
    (j : (frozen (S:=S) (B:=B) p large logs nodes sep).Probe)
    (β : (frozen (S:=S) (B:=B) p large logs nodes sep).Choice q t) :
    OwnedReadout.Scalar (appendixOwner p) L :=
  OrderedNativeReadout.child p D basis (capacity p large logs) (room p large logs) nodes sep q t j β

theorem scalar_value (q : ℕ) (t : (frozen (S:=S) (B:=B) p large logs nodes sep).Point)
    (j : (frozen (S:=S) (B:=B) p large logs nodes sep).Probe)
    (β : (frozen (S:=S) (B:=B) p large logs nodes sep).Choice q t) (x : CopyCuts.Port p.N p.k → Bool) :
    OwnedReadout.scalarValue (appendixOwner p) (scalar p large logs D basis nodes sep q t j β) x=
      NativePublicFamily.weight D (frozen (S:=S) (B:=B) p large logs nodes sep) t j *
        ∏g : Fin 64,D.embed (OrderedNativeLocal.factor p (row p) (col p)
          (frozen (S:=S) (B:=B) p large logs nodes sep) D basis q t j β g x) :=
  OrderedNativeReadout.child_value p D basis (capacity p large logs) (room p large logs) nodes sep q t j β x

end Paper7.OrdinaryMenuPublic.OrderedNativeSchedule
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeSchedule.actual_arity
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeSchedule.capacity
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeSchedule.mass
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeSchedule.room
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeSchedule.scalar_value
