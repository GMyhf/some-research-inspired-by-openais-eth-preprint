import Paper7.AlgebraPermissionTransferSolver
import Paper7.AlgebraPermissionExposedCramer

/-! Join the executable public solver to the returned integer sample
array. The final exact integer division recovers the original count. -/
namespace Paper7.PermissionTransferDecoded
open Finset DefinitionalCNF CNFCloning ExposureSeats PermissionExposedGeometry
  PermissionExposedOriginal PermissionTransferRank PermissionTransferTables PermissionTransferSolver
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
def read (h:ℕ) (ys:Vector ℤ (nrow h)):ℤ:=
  let a:=solve h
  (List.ofFn (fun i:Fin (nrow h)=>a.num.get i*ys.get i)).sum/a.den

variable {V:Type} [Fintype V] (F:CNF V)
local notation "h" => Fintype.card (Position F)
theorem physical (used:Function.Surjective (owner F)) (g:∀u:Sample h,Geometry (query F u))
    (pol:∀u:Sample h,Units (g u).slot→Bool) (n p H dt:ℕ):
    read h (Vector.ofFn (fun i=>let u:=axes h i
      PermissionExposedRun.value (query F u) (g u) (pol u) n p H dt))=Fintype.card {z:V→Bool // Holds F z}:=by
  rw [read,den,List.sum_ofFn]
  simp only [nums,vec]
  have eq:=(axes h).sum_comp (fun u=>PermissionTransferCramer.num h u*
    PermissionExposedRun.value (query F u) (g u) (pol u) n p H dt)
  rw [eq];exact PermissionExposedCramer.exact_division F used g pol n p H dt

variable [DecidableEq V]
local notation "G" => encode F
local notation "H₀" => Fintype.card (Position G)
theorem ordinary (three:∀C∈F,C.length≤3)
    (pol:∀u:Sample H₀,Units (PermissionExposedCramer.geometry F three u).slot→Bool) (n p H dt:ℕ):
    read H₀ (Vector.ofFn (fun i=>let u:=axes H₀ i
      PermissionExposedRun.value (query G u) (PermissionExposedCramer.geometry F three u) (pol u) n p H dt))=
      Fintype.card {z:V→Bool // Holds F z}:=by
  rw [physical G (PermissionUniversalSize.positive_occ F),Fintype.card_congr (solutionEquiv F)]

#print axioms physical
#print axioms ordinary
end Paper7.PermissionTransferDecoded
