import SectionPermittedChoice
set_option maxHeartbeats 1600000
namespace Paper7.CP131CarrierOrder.SectionQuantifier
open DefinitionalCNF CNFCloning PermissionDiagonalSource
open PermissionDiagonalOriginal PermissionDiagonalOrder PermissionDiagonalGeometry
open PermissionUniversalAugmentedSize PermissionUniversalMarkedCNF PermissionUniversalPath
open PermissionUniversalSoft FinitePrecision
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

/-- At the proved physical height, equality of the optimally reduced words is
already equality of the full signed integers. There is no collision from
taking the reduced modulus in the valid range. -/
theorem signed_no_wrap (w k : ℕ) (kw : k≤w) (x y : ℤ)
    (hx : 2*((2:ℤ)^k*x).natAbs < 2^w) (hy : 2*((2:ℤ)^k*y).natAbs < 2^w) :
    (x:Word (w-k)) = (y:Word (w-k)) ↔ x=y := by
  constructor
  · intro e
    have up := (scale_kernel w k kw x y).mpr e
    have eq := congrArg (fun a : Word w => a.valMinAbs) up
    change ((((2:ℤ)^k*x : ℤ):Word w).valMinAbs) =
      ((((2:ℤ)^k*y : ℤ):Word w).valMinAbs) at eq
    rw [PermissionUniversalDecode.center _ hx, PermissionUniversalDecode.center _ hy] at eq
    exact mul_left_cancel₀ (show (2:ℤ)^k ≠ 0 by positivity) eq
  · exact congrArg (Int.cast : ℤ → Word (w-k))

variable {V : Type} [Fintype V]

theorem chosen_size (F : CNF V) (r : Charts F) :
    (cloneBy F r).length = F.length+(Fintype.card V+total F) ∧
    total (cloneBy F r) = total F+2*(Fintype.card V+total F) := by
  have n : Fintype.card (Clone F) = Fintype.card V+total F := clone_card F
  have orig : total (sourceBy F r)=total F := by
    simp [total,sourceBy,List.map_ofFn,Function.comp_def,List.ofFn_getElem_eq_map]
  have edge : total (cycle F)=2*Fintype.card (Clone F) := by
    rw [total,cycle,List.map_ofFn]
    change (List.ofFn (fun _ : Fin (Fintype.card (Clone F)) => (2:ℕ))).sum = _
    simp only [List.ofFn_const,List.sum_replicate,nsmul_eq_mul]
    exact Nat.mul_comm _ _
  constructor
  · simp [cloneBy,sourceBy,cycle,n]
  · have ad (X Y : CNF (Clone F)) : total (X++Y)=total X+total Y := by simp [total]
    rw [cloneBy,ad,orig,edge,n]

theorem chosen_same_padding (F : CNF V) (r s : Charts F) (j p H dt : ℕ) :
    k₀ (cloneBy F r) j = k₀ (cloneBy F s) j ∧
    sourceWidth (cloneBy F r) j p H dt = sourceWidth (cloneBy F s) j p H dt := by
  have dr := dimensions_match (cloneBy F r) j p H dt
  have ds := dimensions_match (cloneBy F s) j p H dt
  dsimp only at dr ds
  rw [(chosen_size F r).1,(chosen_size F r).2] at dr
  rw [(chosen_size F s).1,(chosen_size F s).2] at ds
  have e := dr.symm.trans ds
  exact ⟨congrArg PublicDimensions.kscale e,congrArg PublicDimensions.width e⟩

theorem chosen_fit (F : CNF V) (r : Charts F) (j p H dt : ℕ) :
    2*((2:ℤ)^(k₀ (cloneBy F r) j)*soft (formula (cloneBy F r)) (mat^(j+1))).natAbs
      < 2^(sourceWidth (cloneBy F r) j p H dt) := by
  let A := cloneBy F r
  have b := budget A j
  exact PermissionUniversalPathHeight.fits j (k₀ A j) (mass_ A j) (sourceWidth A j p H dt)
    (formula A) (PermissionUniversalFormula.boolean_rows A (chosen_positive F r))
    b.1 b.2 (by unfold mass_ PermissionUniversalSchedule.mass;positivity) (precision A j p H dt)

/-- At the actual common working width, removing the known dyadic padding preserves the signed soft value for each legal chart. -/
theorem chosen_residue_iff_integer (F : CNF V) (r s : Charts F) (j p H dt : ℕ) :
    let w := sourceWidth (cloneBy F r) j p H dt
    let k := k₀ (cloneBy F r) j
    reducedSoft (cloneBy F r) j w k = reducedSoft (cloneBy F s) j w k ↔
      soft (formula (cloneBy F r)) (mat^(j+1)) =
      soft (formula (cloneBy F s)) (mat^(j+1)) := by
  dsimp only [reducedSoft]
  obtain ⟨k,w⟩ := chosen_same_padding F r s j p H dt
  have second := chosen_fit F s j p H dt
  rw [←k,←w] at second
  exact signed_no_wrap _ _ (actual_width_ge_dyadic (cloneBy F r) j p H dt)
    _ _ (chosen_fit F r j p H dt) second

/-- For either return mode, equality of the measured physical words is exactly equality of the signed soft values. -/
theorem chosen_physical_word_iff_integer (F : CNF V) (r s : Charts F) (j p H dt rank : ℕ)
    (full : Bool) :
    let w := sourceWidth (cloneBy F r) j p H dt
    rawNumeric (cloneBy F r) j w rank full = rawNumeric (cloneBy F s) j w rank full ↔
      soft (formula (cloneBy F r)) (mat^(j+1)) =
      soft (formula (cloneBy F s)) (mat^(j+1)) := by
  let w := sourceWidth (cloneBy F r) j p H dt
  have l : (cloneBy F r).length=(cloneBy F s).length := (chosen_size F r).1.trans (chosen_size F s).1.symm
  have t : total (cloneBy F r)=total (cloneBy F s) := (chosen_size F r).2.trans (chosen_size F s).2.symm
  have k := packet_exact_kernel (cloneBy F r) (cloneBy F s) j w rfl l t
    (actual_width_ge_dyadic (cloneBy F r) j p H dt)
  cases full
  · exact (k.1 rank).trans (chosen_residue_iff_integer F r s j p H dt)
  · exact k.2.trans (chosen_residue_iff_integer F r s j p H dt)

#print axioms signed_no_wrap
#print axioms chosen_residue_iff_integer
#print axioms chosen_physical_word_iff_integer
end
end Paper7.CP131CarrierOrder.SectionQuantifier
