import Paper7.GlobalLayoutCNFContraction
import Paper7.GlobalLayoutSignedSource
import Paper7.GlobalLayoutNativeDecode
import Paper7.NativeDfsRootDirectFile

/-! The first canonical coordinate of an original integral root equals its unsigned count. -/
noncomputable section
namespace Paper7.GlobalLayout.SignedMedia
open SignedSource CNFPorts NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeValueOracle
open NativeDfsLeaf NativeDfsLeaf.RingFiles NativeBinary WordClass.Advice
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeNetwork NativeOrder
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted

set_option maxHeartbeats 85000
theorem scalar (p:Form) (v:ℕ) (meaning:CNFContraction.Ordinary (seed (CNFDirect.problem p)) v):
    (CNFDirect.problem p).answer=encode (CNFLocal.precision p) (v:FinitePrecision.Word (CNFLocal.precision p)):=by
  let h:=CNFDirect.problem p
  let f:=PermissionModulusLift.lifted h.g.s
  let w:=h.g.p
  let deg:=NativeDfsLagrange.Original.real_degree h.g.s
  have step:h.claim=Placed.reduceAt f w 1 (v:Coeff f 1):=by
    rw [←seed_result];change Placed.reduceAt _ _ _ (contraction (seed h).network)=_;rw [meaning];rfl
  have zero_:h.arr 0 0=(v:FinitePrecision.Word w):=by
    unfold Direct.Problem.arr;rw [step]
    have eq:=Placed.coords f (PermissionModulusLift.monic h.g.s) deg w 1 (v:Coeff f 1) (0:Fin 1) (0:Fin (_+1))
    exact eq.trans ((congrArg (TruncatedProbeMenu.reduce w) (NativeOrder.scalar_coordinate (PermissionModulusLift.monic h.g.s)
      (by have:=deg;omega) (by decide:0<1) v)).trans (map_natCast ..))
  change PermissionCoordinateInput.words w 1 (fun j=>h.arr j 0)=_
  rw [PermissionCoordinateInput.words,show List.range 1=[0] from rfl,List.flatMap_cons,List.flatMap_nil,List.append_nil,zero_];rfl

end Paper7.GlobalLayout.SignedMedia
#print axioms Paper7.GlobalLayout.SignedMedia.scalar
