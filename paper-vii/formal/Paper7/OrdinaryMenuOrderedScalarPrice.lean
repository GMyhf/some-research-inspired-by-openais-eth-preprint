import Paper7.OrdinaryMenuOrderedScalarSource
import Paper7.OrdinaryMenuOrderedPrinted

/-! Price of the complete genuine D scalar family. The actual original
modulus, indexed probe points, canonical group lifts and public linear
interpolation row determine the readout. Its integral lift and terminal
parity are proved by OrderedScalarSource, so this application has no
separate terminal-correctness assumption. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedScalarPrice
open DefinitionalCNF CNFCloning OrdinaryPermissions CopyCuts
open OrdinaryMenuCore.Padded OrderedExtents OrderedMain OrderedJoint
open OrderedScalarSource SourceUnions HeavyWords RouteBias Filter
open scoped Classical BigOperators Topology
attribute [local irreducible] OrderedExtents.Input.F
local instance (p : OrderedExtents.Input) : Nonempty (Fin p.k) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies p.N)

variable (p : OrderedExtents.Input) (large : 2≤p.N)
  (logs : max 101000000 (SourceSchedule.cutoff 3)≤Nat.clog 2 p.N)

def cost (q : ℕ) := Fintype.card (OrderedScalarSource.Index p large logs q)

def terms (q : ℕ) (i : Fin (cost p large logs q)) :
    OwnedReadout.Scalar (appendixOwner p) NativeScalar.Common :=
  OrderedScalarSource.entry p large logs q
    ((Fintype.equivFin (OrderedScalarSource.Index p large logs q)).symm i)

theorem sum_actual (q : ℕ) (x : Port p.N p.k → Bool) :
    NativeScalar.inclusion (OrderedScalarSource.output p large logs q x)=
      ∑i,OwnedReadout.scalarValue (appendixOwner p) (terms p large logs q i) x := by
  rw [OrderedScalarSource.output_sum]
  exact (Equiv.sum_comp (Fintype.equivFin (OrderedScalarSource.Index p large logs q)).symm
    (fun i=>OwnedReadout.scalarValue (appendixOwner p)
      (OrderedScalarSource.entry p large logs q i) x)).symm

theorem price {k : ℕ} (fixed : Fin k→Bool) (w : OrderedPrices.Witness p fixed) (q : ℕ) :
    1≤(cost p large logs q:ℚ)/(2:ℚ)^TwoSchedule.margin (p.N/6) (3840*(depthIndex p+1)) ∧
      2^logarithmicMargin p.N≤cost p large logs q := by
  letI : Nonempty (Fin (mainGroups (names p k))) := Fin.pos_iff_nonempty.mp w.groups
  have exactSum (x : Port p.N p.k→Bool) :
      NativeScalar.inclusion (OrderedScalarSource.output p large logs q x)=
        (∑i,OwnedReadout.scalarValue (appendixOwner p) (terms p large logs q i) x)+
        ∑j : Fin 0,OwnedReadout.jetValue (OrderedMain.owner p fixed w.sites w.groups)
          (Fin.elim0 j : OwnedReadout.Jet (OrderedMain.owner p fixed w.sites w.groups)
            NativeScalar.Common (Fin.elim0 j)) x := by
    simpa using sum_actual p large logs q x
  have lower:=OrderedPrices.parity p fixed w (fun j:Fin 0=>Fin.elim0 j)
    (terms p large logs q) (fun j:Fin 0=>Fin.elim0 j)
    NativeScalar.inclusion NativeScalar.commonReduce NativeScalar.inclusion_injective
    (OrderedScalarSource.output p large logs q) NativeScalar.common_residue_two exactSum
    (OrderedScalarSource.output_residue p large logs fixed q)
  constructor
  · simpa [OwnedReadout.price,mul_one_div] using lower.1
  · simpa using lower.2

theorem original : ∃n₀ : ℕ,∀p : OrderedExtents.Input,n₀≤p.N→
    ∃(large : 2≤p.N)
      (logs : max 101000000 (SourceSchedule.cutoff 3)≤Nat.clog 2 p.N),
      ∀q : ℕ,2^logarithmicMargin p.N≤cost p large logs q := by
  obtain ⟨m₀,witness⟩:=OrderedPrinted.joint_source
  obtain ⟨l₀,logarithm⟩:=eventually_atTop.mp
    (MainSparse.clog_atTop.eventually
      (eventually_ge_atTop (max 101000000 (SourceSchedule.cutoff 3))))
  refine ⟨max 2 (max m₀ l₀),?_⟩
  intro p enough
  have large : 2≤p.N := by omega
  have logs : max 101000000 (SourceSchedule.cutoff 3)≤Nat.clog 2 p.N :=
    logarithm _ (by omega)
  obtain ⟨w⟩:=witness p (by omega)
  exact ⟨large,logs,fun q=>(price p large logs (OrderedPrinted.signs p) w q).2⟩

theorem real_rate : ∃n₀ : ℕ,∀p : OrderedExtents.Input,n₀≤p.N→
    ∃(large : 2≤p.N)
      (logs : max 101000000 (SourceSchedule.cutoff 3)≤Nat.clog 2 p.N),
      ∀q : ℕ,(2:ℝ)^((p.N:ℝ)/(96337920000*Real.sqrt (Real.logb 2 p.N)))≤
        cost p large logs q := by
  obtain ⟨m₀,source⟩:=original
  obtain ⟨l₀,rate⟩:=OrderedPrices.explicit_rate
  refine ⟨max m₀ l₀,?_⟩
  intro p enough
  obtain ⟨large,logs,lower⟩:=source p (by omega)
  exact ⟨large,logs,fun q=>rate p.N (by omega) _ (lower q)⟩

end Paper7.OrdinaryMenuPublic.OrderedScalarPrice
#print axioms Paper7.OrdinaryMenuPublic.OrderedScalarPrice.sum_actual
#print axioms Paper7.OrdinaryMenuPublic.OrderedScalarPrice.price
#print axioms Paper7.OrdinaryMenuPublic.OrderedScalarPrice.original
#print axioms Paper7.OrdinaryMenuPublic.OrderedScalarPrice.real_rate
