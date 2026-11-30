import Paper7.AlgebraPermissionExposedOriginal
import Paper7.AlgebraPermissionTransferCoefficientHeight
import Paper7.AlgebraPermissionUniversalLinearOriginal

/-! The explicit public integer coefficients from the Gram table,
applied to the actual returned words. Optional ordinary cloning covers
unused declared inputs, with a unique extension of each assignment. -/
namespace Paper7.PermissionExposedCramer
open Finset DefinitionalCNF CNFCloning ExposureSeats PermissionExposedGeometry
  PermissionExposedOriginal PermissionTransferRank PermissionTransferResponse
  PermissionTransferCramer PermissionUniversalSoft
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V)
local notation "h" => Fintype.card (Position F)

theorem public_sum (used:Function.Surjective (owner F)) (g:∀u:Sample h,Geometry (query F u))
    (pol:∀u:Sample h,Units (g u).slot→Bool) (n p H dt:ℕ):
    ∑u:Sample h,num h u*PermissionExposedRun.value (query F u) (g u) (pol u) n p H dt=
      den h*(Fintype.card {z:V→Bool // Holds F z}:ℤ):=by
  let φ:=Int.castRingHom ℚ
  let W:=formula F
  have eq (A:PermissionClausePath.M):φ (soft W A)=soft (fun z=>φ (W z)) (φ.mapMatrix A):=mapped φ W A
  have sampled (u:Sample h):φ (soft W (integer u))=soft (fun z=>φ (W z)) (point u):=
    (eq _).trans (congrArg (soft (fun z=>φ (W z))) (actual_grid u))
  have solved:=all_soft (theta h) (decoded h) (fun z=>φ (W z))
  have rhs:soft (fun z=>φ (W z)) 1=(Fintype.card {z:V→Bool // Holds F z}:ℚ):=by
    have one_:=eq 1;rw [map_one] at one_
    rw [←one_];simp [W,PermissionUniversalSoft.count,φ]
  rw [rhs] at solved
  simp_rw [←sampled,theta,div_mul_eq_mul_div] at solved
  rw [←sum_div,div_eq_iff (show (den h:ℚ)≠0 by exact_mod_cast nonzero h)] at solved
  simp_rw [at_point F _ _ _ used]
  rw [mul_comm]
  simp only [W,φ,Int.coe_castRingHom] at solved
  exact_mod_cast solved

theorem exact_division (used:Function.Surjective (owner F)) (g:∀u:Sample h,Geometry (query F u))
    (pol:∀u:Sample h,Units (g u).slot→Bool) (n p H dt:ℕ):
    (∑u:Sample h,num h u*PermissionExposedRun.value (query F u) (g u) (pol u) n p H dt)/den h=
      Fintype.card {z:V→Bool // Holds F z}:=by
  rw [public_sum F used g pol n p H dt,Int.mul_ediv_cancel_left _ (nonzero h)]

variable [DecidableEq V]
local notation "G" => encode F
local notation "H₀" => Fintype.card (Position G)

noncomputable def geometry (three:∀C∈F,C.length≤3) (u:Sample H₀):Geometry (query G u):=
  Classical.choice (PermissionExposedOriginal.geometry G (PermissionUniversalLinearOriginal.small F)
    (encode_width F three) u)

theorem ordinary (three:∀C∈F,C.length≤3) (pol:∀u:Sample H₀,Units (geometry F three u).slot→Bool)
    (n p H dt:ℕ):
    (∑u:Sample H₀,num H₀ u*PermissionExposedRun.value (query G u) (geometry F three u) (pol u) n p H dt)/
      den H₀=Fintype.card {z:V→Bool // Holds F z}:=by
  rw [exact_division G (PermissionUniversalSize.positive_occ F),Fintype.card_congr (solutionEquiv F)]

#print axioms public_sum
#print axioms exact_division
#print axioms ordinary
end Paper7.PermissionExposedCramer
