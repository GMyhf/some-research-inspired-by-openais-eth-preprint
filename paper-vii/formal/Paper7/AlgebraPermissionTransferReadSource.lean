import Paper7.AlgebraPermissionTransferReadBudget
import Paper7.AlgebraPermissionTransferDecoded

/-! The mathematical values in the physical dot products are the
source Cramer coefficients and the complete actual exposed-child
reply sum, in exactly the row order used by the generator. -/
namespace Paper7.PermissionTransferReadSource
open Finset DefinitionalCNF CNFCloning ExposureSeats PermissionTransferRank PermissionTransferTables
  PermissionTransferGramOriginal PermissionExposedOriginal PermissionTransferCramer
  PermissionTransferCombined PermissionTransferIndices
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable

theorem num (h:ℕ) (i:Fin (nrow h)):numer (nrow h) (ncol h) (row_ h) (target h) i=PermissionTransferCramer.num h (axes h i):=by
  unfold numer PermissionTransferRowSums.contraction
  rw [list_,List.sum_ofFn]
  have cf (j:Fin (ncol h)):cof (nrow h) (ncol h) j (row_ h) (target h)=(gram h).cramer (v h) (order h j):=PermissionTransferGramOriginal.cofactor h j
  simp only [row_fin,sample_cell,cf]
  exact (order h).sum_comp (fun j=>A h (axes h i) j*(gram h).cramer (v h) j)

def data_ (h:ℕ) (f:Sample h→ℤ) (i:ℕ):ℤ:=if hi:i<nrow h then f (axes h ⟨i,hi⟩) else 0

theorem total (h:ℕ) (f:Sample h→ℤ):sum_ (nrow h) (ncol h) (row_ h) (target h) (data_ h f)=
    ∑u:Sample h,PermissionTransferCramer.num h u*f u:=by
  unfold sum_ PermissionTransferRowSums.contraction
  rw [list_,List.sum_ofFn]
  simp only [num,data_,Fin.is_lt,dif_pos]
  exact (axes h).sum_comp (fun u=>PermissionTransferCramer.num h u*f u)

variable {V:Type} [Fintype V] (F:CNF V)
local notation "h" => Fintype.card (Position F)
noncomputable def reply (geom:∀u:Sample h,PermissionExposedGeometry.Geometry (query F u))
    (pol:∀u:Sample h,ExposureSeats.Units (geom u).slot→Bool) (n p H dt:ℕ) (u:Sample h):ℤ:=
  PermissionExposedRun.value (query F u) (geom u) (pol u) n p H dt

theorem original (used:Function.Surjective (owner F)) (geom:∀u:Sample h,PermissionExposedGeometry.Geometry (query F u))
    (pol:∀u:Sample h,ExposureSeats.Units (geom u).slot→Bool) (n p H dt:ℕ):
    sum_ (nrow h) (ncol h) (row_ h) (target h) (data_ h (reply F geom pol n p H dt))=
      PermissionTransferCramer.den h*(Fintype.card {z:V→Bool // Holds F z}:ℤ):=by
  rw [total];exact PermissionExposedCramer.public_sum F used geom pol n p H dt

theorem models (used:Function.Surjective (owner F)): Fintype.card {z:V→Bool // Holds F z}≤2^h:=
  (PermissionUniversalFormula.limit F).trans (Nat.pow_le_pow_right (by decide) (Fintype.card_le_of_surjective (owner F) used))

#print axioms num
#print axioms original
#print axioms models
end Paper7.PermissionTransferReadSource
