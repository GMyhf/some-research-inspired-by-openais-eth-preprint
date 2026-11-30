import Paper7.AlgebraNativeOriginalScalar
import Paper7.OrdinaryMenuOrderedNativeSchedule

/-! The actual D scalar source on the chronological permission input.
The original wire count selects its binary modulus and actual indexed
probe points. The schedule proves that every point fits. Exact unit
differences, faithful scalar lifting, integral terminal recovery and its
parity are all derived here, rather than requested from a caller. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedScalarSource
open DefinitionalCNF CNFCloning OrdinaryPermissions CopyCuts SourceFormula
open NativeNetwork NativeShadow NativeShadow.Frozen NativeMesh
open OrdinaryMenuCore.Padded OrderedExtents OrderedJoint OrderedNativeSchedule
open scoped Classical BigOperators
attribute [local irreducible] OrderedExtents.Input.F

abbrev mass (p : OrderedExtents.Input) := Observations.mass (OrderedNativeSchedule.arity p) (OrderedNativeSchedule.batches p)
abbrev spec (p : OrderedExtents.Input) := NativeScalar.originalSpec (mass p)
abbrev Coeff (p : OrderedExtents.Input) := NativeScalar.Integral (spec p)
def probeCount (p : OrderedExtents.Input) := mass p*(2^(OrderedNativeSchedule.arity p+1)-1)+1

def nodes (p : OrderedExtents.Input) :
    Points (OrderedNativeSchedule.arity p) (depthIndex p+1) → Fin (probeCount p) → Coeff p :=
  fun _=>NativeScalar.originalPoint (mass p) (probeCount p)

variable (p : OrderedExtents.Input) (large : 2≤p.N)
  (logs : max 101000000 (SourceSchedule.cutoff 3)≤Nat.clog 2 p.N)

include large logs in
theorem probe_room : probeCount p≤2^(PermissionModulusSchedule.degree (mass p)) := by
  have ordered:=OrderedNativeSchedule.order p large logs
  have count:=OrderedNativeSchedule.mass p large logs
  have power : 2^(OrderedNativeSchedule.arity p+1)≤mass p := by
    change 2^(OrderedNativeSchedule.arity p+1)≤Observations.mass (OrderedNativeSchedule.arity p) (OrderedNativeSchedule.batches p)
    rw [count]
    change 2^(OrderedNativeSchedule.arity p+1)≤3*2^(p.level-2)
    have small : OrderedNativeSchedule.arity p+1≤p.level-2 := by omega
    have h:=Nat.pow_le_pow_right (by decide : 1≤2) small
    omega
  have positive : 0<2^(OrderedNativeSchedule.arity p+1) := by positivity
  have split : 2^(OrderedNativeSchedule.arity p+1)-1+1=2^(OrderedNativeSchedule.arity p+1) := Nat.sub_add_cancel positive
  have square : probeCount p≤mass p^2 := by
    unfold probeCount
    nlinarith
  have bounded : probeCount p≤(max 2 (mass p))^4 :=
    square.trans ((Nat.pow_le_pow_left (Nat.le_max_right 2 (mass p)) 2).trans
      (Nat.pow_le_pow_right (by omega : 1≤max 2 (mass p)) (by decide : 2≤4)))
  exact NativeScalar.point_capacity (mass p) (probeCount p) bounded

include large logs in
theorem separated (t : Points (OrderedNativeSchedule.arity p) (depthIndex p+1)) :
    NativeProbes.Separated (nodes p t) :=
  NativeScalar.original_separated (mass p) (probeCount p) (probe_room p large logs)

abbrev frozen : Frozen (Coeff p)
    (OrderedNativeLocal.graph (h:=OrderedNativeSchedule.batches p) (B:=Coeff p) p (OrderedNativeSchedule.row p) (OrderedNativeSchedule.col p)) :=
  OrderedNativeSchedule.frozen p large logs (nodes p) (separated p large logs)

def order (p : OrderedExtents.Input) : NativeShadow.Order (Coeff p) (Coeff p) NativeScalar.Common :=
  NativeScalar.scalarOrder (spec p)

def basis (p : OrderedExtents.Input) := NativeScalar.basis (spec p)

def scalar (q : ℕ) (t : (frozen p large logs).Point)
    (j : (frozen p large logs).Probe) (β : (frozen p large logs).Choice q t) :
    OwnedReadout.Scalar (appendixOwner p) NativeScalar.Common :=
  OrderedNativeSchedule.scalar p large logs (order p) (basis p) (nodes p)
    (separated p large logs) q t j β

def terminal (q : ℕ) (x : Port p.N p.k → Bool) : Coeff p :=
  OrderedNativeLocal.terminal p (OrderedNativeSchedule.row p) (OrderedNativeSchedule.col p) (frozen p large logs)
    (order p) (basis p) q x

def output (q : ℕ) (x : Port p.N p.k → Bool) : NativeScalar.CommonIntegers :=
  NativeScalar.integerMap (spec p) (terminal p large logs q x)

theorem output_value (q : ℕ) (x : Port p.N p.k → Bool) :
    NativeScalar.inclusion (output p large logs q x)=
      ∑t : (frozen p large logs).Point,∑j : (frozen p large logs).Probe,
        ∑β : (frozen p large logs).Choice q t,
          OwnedReadout.scalarValue (appendixOwner p) (scalar p large logs q t j β) x :=
  OrderedNativeReadout.whole_terminal p (order p) (basis p)
    (OrderedNativeSchedule.capacity p large logs) (OrderedNativeSchedule.room p large logs) (nodes p) (separated p large logs) q x

theorem output_residue {k : ℕ} (fixed : Fin k → Bool) (q : ℕ)
    (x : Port p.N p.k → Bool) :
    NativeScalar.commonReduce (output p large logs q x)=
      (OrderedCount.answer p fixed x : NativeScalar.CommonResidue) :=
  OrderedNativeLocal.terminal_residue p (OrderedNativeSchedule.row p) (OrderedNativeSchedule.col p) (frozen p large logs)
    (order p) (basis p) (NativeScalar.scalarReduce (spec p))
    NativeScalar.common_residue_two fixed q x

abbrev Index (q : ℕ) :=
  Σt : (frozen p large logs).Point,(frozen p large logs).Probe × (frozen p large logs).Choice q t

def entry (q : ℕ) (i : Index p large logs q) :
    OwnedReadout.Scalar (appendixOwner p) NativeScalar.Common :=
  scalar p large logs q i.1 i.2.1 i.2.2

theorem output_sum (q : ℕ) (x : Port p.N p.k → Bool) :
    NativeScalar.inclusion (output p large logs q x)=
      ∑i : Index p large logs q,OwnedReadout.scalarValue (appendixOwner p)
        (entry p large logs q i) x := by
  simpa only [Fintype.sum_sigma,Fintype.sum_prod_type,entry] using output_value p large logs q x

end Paper7.OrdinaryMenuPublic.OrderedScalarSource
#print axioms Paper7.OrdinaryMenuPublic.OrderedScalarSource.probe_room
#print axioms Paper7.OrdinaryMenuPublic.OrderedScalarSource.separated
#print axioms Paper7.OrdinaryMenuPublic.OrderedScalarSource.output_value
#print axioms Paper7.OrdinaryMenuPublic.OrderedScalarSource.output_residue
#print axioms Paper7.OrdinaryMenuPublic.OrderedScalarSource.output_sum
