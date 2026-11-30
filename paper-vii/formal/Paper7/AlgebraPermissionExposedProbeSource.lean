import Paper7.AlgebraPermissionExposedProbe
import Paper7.AlgebraPermissionTransferDecoded

/-! Use the complete fixed negative-one probe at every point of the
original nonadaptive sample grid. Full public-unit removal gives the
same exact integer as the designated source child. -/
namespace Paper7.PermissionExposedProbeSource
open Finset DefinitionalCNF CNFCloning SourceFormula SourceSeats ExposureSeats
  PermissionTransferRank PermissionExposedGeometry PermissionExposedOriginal PermissionTransferTables
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V)

noncomputable def read (g:Geometry F) (pol:Units g.slot→Bool) (p H dt:ℕ):ℤ:=
  let w:=PermissionExposedRun.precision F p H dt
  let U:=∏h:Fin 64,PermissionExposedProbe.unitAt F g.slot g.good g.l g.c g.load pol w h
  (((U⁻¹:(FinitePrecision.Word w)ˣ):FinitePrecision.Word w)*PermissionExposedProbe.probe F g.slot g.good pol w).valMinAbs

theorem same (g:Geometry F) (pol:Units g.slot→Bool) (n p H dt:ℕ):
    read F g pol p H dt=PermissionExposedRun.value F g pol n p H dt:=by
  let w:=PermissionExposedRun.precision F p H dt
  have zero:(2:FinitePrecision.Word w)^w=0:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^w)
  have nil:(2:FinitePrecision.Word w)^(w+1)=0:=by rw [pow_succ,zero,zero_mul]
  unfold read PermissionExposedRun.value;dsimp only
  rw [PermissionExposedProbe.actual F g.slot g.good g.l g.c g.load 0 g.core pol w w nil,
    PermissionExposedWord.actual F g.slot g.good g.l g.c g.load 0 g.core pol w n,←mul_assoc,Units.inv_mul,one_mul,
    ←mul_assoc,Units.inv_mul,one_mul]

variable [DecidableEq V]
local notation "G" => encode F
local notation "h" => Fintype.card (Position G)
theorem ordinary (three:∀C∈F,C.length≤3) (pol:∀u:Sample h,Units (PermissionExposedCramer.geometry F three u).slot→Bool)
    (p H dt:ℕ):
    PermissionTransferDecoded.read h (Vector.ofFn (fun i=>let u:=axes h i
      read (query G u) (PermissionExposedCramer.geometry F three u) (pol u) p H dt))=Fintype.card {z:V→Bool // Holds F z}:=by
  simpa only [same (n:=0)] using PermissionTransferDecoded.ordinary F three pol 0 p H dt

#print axioms same
#print axioms ordinary
end Paper7.PermissionExposedProbeSource
