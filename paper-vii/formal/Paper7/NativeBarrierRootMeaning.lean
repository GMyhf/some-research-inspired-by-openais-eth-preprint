import Paper7.NativeBarrierRootTableOrder
import Paper7.NativeBarrierWordMap
import Paper7.NativeDfsPackingOrigin

/-! Every physical row coordinate is the reduction of the coefficient
of one integral host. The actual complete Hermite fold therefore
returns the full original host contraction at the root precision. -/
noncomputable section
namespace Paper7.NativeBarrierRecovery
open NativeDfsControl NativeDfsControl.Files NativeDfsOrigin NativeDfsOrigin.Table
open NativeBarrier NativeBarrierHost NativeNetwork NativePackets NativeMesh NativeBudget
open NativeDfsLagrange.Original PermissionJetRingRegisters PermissionCoordinateInput
open Polynomial FinitePrecision
open scoped Polynomial BigOperators

def Root.f (r:Root):TruncatedProbeMenu.Base[X]:=PermissionModulusLift.lifted r.s
theorem Root.monic (r:Root):r.f.Monic:=PermissionModulusLift.monic r.s
abbrev Root.A (r:Root):Type:=NativeOrder.Coeff r.f r.ell
abbrev Root.R (r:Root):Type:=NativeOrder.QCoeff r.f r.ell
def Root.integralPacking (r:Root):=
  packing r.γ r.copies r.switch (NativeBarrier.table r.A r.h)
def Root.basis (r:Root):Module.Basis (Fin r.f.natDegree×Fin r.ell) TruncatedProbeMenu.Base r.A:=
  NativeOrder.twoBasis (f:=r.f) r.monic
    (show 0<r.f.natDegree by rw [show r.f.natDegree=n0 r.s+1 from real_degree r.s];omega) r.ell

def Root.jetIndex (r:Root) (i:Fin r.C):Fin r.ell:=
  ⟨i.val/(n0 r.s+1),(Nat.div_lt_iff_lt_mul (by omega:0<n0 r.s+1)).mpr i.isLt⟩
def Root.extensionIndex (r:Root) (i:Fin r.C):Fin (n0 r.s+1):=
  ⟨i.val%(n0 r.s+1),Nat.mod_lt _ (by omega)⟩
def Root.originalIndex (r:Root) (i:Fin r.C):Fin r.f.natDegree×Fin r.ell:=
  ((finCongr (real_degree r.s)).symm (r.extensionIndex i),r.jetIndex i)

theorem Root.rational_comm (r:Root):
    (NativeOrder.toRational r.f r.ell).comp (algebraMap TruncatedProbeMenu.Base r.A)=
      (algebraMap ℚ r.R).comp NativeCauchy.rationalMap:=
  IsLocalization.ringHom_ext TruncatedProbeMenu.oddDenominators (Subsingleton.elim _ _)

theorem Point.original_coordinate (q:Point) (d:ℕ) (i:Fin q.root.C):
    q.coords d i.val=TruncatedProbeMenu.reduce q.w
      (q.root.basis.repr
        ((NativeShadow.localPoly q.root.integralPacking q.t).coeff d)
        (q.root.originalIndex i)):=by
  exact NativeBarrierWord.chart_coordinate q.root.f
    (PermissionModulusLift.monic q.root.s) (real_degree q.root.s)
    q.w q.root.ell q.root.γ q.root.copies q.root.switch q.t.val d
    (q.root.jetIndex i) (q.root.extensionIndex i)

theorem Problem.accumulator_sum (r:Problem) (j:ℕ):
    r.table.accumulator j=∑i:NativeDfsOrigin.Row r.root.parent.a r.root.parent.u r.root.parent.M,
      multiplier r.root.parent.B r.root.parent.p (NativeDfsOrigin.numerator i) (NativeDfsOrigin.denominator i)*
        ((r.values i j).val:FinitePrecision.Word (r.root.parent.B+r.root.parent.p)):=by
  change fold r.entries (fun _=>0) j=_
  rw [r.original_order]
  exact NativeDfsOrigin.Table.original_sum r.root.parent r.values j

theorem Root.packing_wires (r:Root):wires r.integralPacking.P=r.M:=rfl

attribute [local irreducible] Root.basis Root.originalIndex Point.coords NativeShadow.localPoly
  NativePackets.wires NativeNetwork.contraction TruncatedProbeMenu.reduce

theorem Problem.measured_coordinate (r:Problem) (j:Fin r.root.C)
    (i:NativeDfsOrigin.Row (r.root.k+1) r.root.u r.root.M):
    r.values i j.val=TruncatedProbeMenu.reduce (r.root.p+extra r.root.M i.1)
      (r.root.basis.repr (NativeDfsOrigin.Packed.entry r.root.integralPacking i)
        (r.root.originalIndex j)):=by
  have measured:=Point.original_coordinate (r.point i.1) i.2.val j
  dsimp only [Problem.point,Point.w] at measured
  unfold Problem.values NativeDfsOrigin.Packed.entry
  dsimp only [Problem.point]
  exact measured

theorem Problem.original_coordinate (r:Problem) (hu:0<r.root.u) (uw:r.root.u≤r.root.M)
    (j:Fin r.root.C):
    2^r.root.parent.B∣(r.table.accumulator j.val).val ∧
      publicShift r.root.p r.root.parent.B (r.table.accumulator j.val)=
        TruncatedProbeMenu.reduce r.root.p
          (r.root.basis.repr (contraction (Netw r.root.γ r.root.copies r.root.switch
            (NativeBarrier.table r.root.A r.root.h))) (r.root.originalIndex j)):=by
  have foundation:=NativeDfsOrigin.Packed.original_coordinate
    (J:=Fin r.root.f.natDegree×Fin r.root.ell) (u:=r.root.u)
    r.root.integralPacking (NativeOrder.toRational r.root.f r.root.ell)
  have recovered:=foundation
    (Nat.zero_lt_succ _) hu (hu.trans_le uw) uw
    (NativeOrder.toRational_injective r.root.monic r.root.ell)
    r.root.rational_comm r.root.basis (r.root.originalIndex j) r.root.p
    (fun i=>r.values i j.val) (r.measured_coordinate j)
  rw [r.accumulator_sum]
  exact recovered

def Root.answer (r:Root):List Bool:=
  words r.p r.C (fun i=>array r.f (PermissionModulusLift.monic r.s) (real_degree r.s)
    (NativeBarrierWord.quotient r.f r.p r.ell
      (contraction (Netw r.γ r.copies r.switch (NativeBarrier.table r.A r.h))))
    (i/(n0 r.s+1)) (i%(n0 r.s+1)))

theorem Problem.original_output (r:Problem) (hu:0<r.root.u) (uw:r.root.u≤r.root.M):
    r.table.output=r.root.answer:=by
  unfold NativeDfsOrigin.Table.Problem.output Root.answer words
  apply List.flatMap_congr
  intro i hi
  apply congrArg (NativeBinary.encode r.root.p)
  have valid:i<r.root.C:=List.mem_range.mp hi
  have exact_:= (r.original_coordinate hu uw ⟨i,valid⟩).2
  unfold Root.basis Root.originalIndex at exact_
  have repr_:=NativeBarrierWord.array_quotient r.root.f (PermissionModulusLift.monic r.root.s)
    (real_degree r.root.s) r.root.p r.root.ell
    (contraction (Netw r.root.γ r.root.copies r.root.switch (NativeBarrier.table r.root.A r.root.h)))
    (r.root.jetIndex ⟨i,valid⟩) (r.root.extensionIndex ⟨i,valid⟩)
  exact exact_.trans repr_.symm

abbrev Admissible:={r:Problem//0<r.root.u ∧ r.root.u≤r.root.M}

theorem original_answer:
    Computes (fun r:Admissible=>r.val.source) (fun r=>r.val.root.answer):=by
  apply (Problem.original_file.reindex (fun r:Admissible=>r.val)).congr
  intro r
  exact r.val.original_output r.property.1 r.property.2

end Paper7.NativeBarrierRecovery
#print axioms Paper7.NativeBarrierRecovery.Problem.original_coordinate
#print axioms Paper7.NativeBarrierRecovery.original_answer
