import Paper7.AlgebraTreePreprocessCorrect
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Reading a reduced entry from the specified list of residue representatives
uses one field subtraction and one valuation comparison per candidate. -/

namespace Paper7.TreeDescent.Elimination

open Computation

/-- Counts tested candidates. Each success returns its original input index. -/
def firstMatch : (n : ℕ) → (Fin n → Bool) → Computation (Option (Fin n))
  | 0, _ => pure none
  | n+1, f => (primitive (f 0)).bind fun yes => if yes then pure (some 0)
      else (firstMatch n (fun i => f i.succ)).map (Option.map Fin.succ)

theorem firstMatch_bound (n : ℕ) (f : Fin n → Bool) : (firstMatch n f).steps ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    cases h : f 0
    · simp only [firstMatch,Computation.bind,primitive,h,Bool.false_eq_true,↓reduceIte,Computation.map]
      have := ih (fun i => f i.succ)
      omega
    · simp [firstMatch,Computation.bind,primitive,h,Computation.pure]

theorem firstMatch_found (n : ℕ) (f : Fin n → Bool) (existsHit : ∃ i, f i = true) :
    ∃ i, (firstMatch n f).value = some i ∧ f i = true := by
  induction n with
  | zero => obtain ⟨i,_⟩ := existsHit; exact i.elim0
  | succ n ih =>
    cases h : f 0
    · have tail : ∃ i : Fin n, f i.succ = true := by
        obtain ⟨j,hj⟩ := existsHit
        cases j using Fin.cases with
        | zero => simp [h] at hj
        | succ j => exact ⟨j,hj⟩
      obtain ⟨i,hi,hit⟩ := ih (fun i => f i.succ) tail
      exact ⟨i.succ,by simp [firstMatch,Computation.bind,primitive,h,Computation.map,hi],hit⟩
    · exact ⟨0,by simp [firstMatch,Computation.bind,primitive,h,Computation.pure],h⟩

variable (O K : Type*) [CommRing O] [IsDomain O] [ValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]

theorem same_residue (x y : O) : IsLocalRing.residue O x = IsLocalRing.residue O y ↔
    ValuationRing.valuation O K (algebraMap O K x - algebraMap O K y) < 1 := by
  let e := ValuationRing.equivInteger O K
  rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  change ¬IsUnit (x-y) ↔ _
  rw [←MulEquiv.isUnit_map e, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  change ValuationRing.valuation O K (algebraMap O K (x-y)) < 1 ↔ _
  rw [map_sub]

/-- The tested argument is the computed field element itself. -/
noncomputable def digitCompare {q : ℕ} (digit : Fin q → O) (z : K) (i : Fin q) : Bool :=
  decide (ValuationRing.valuation O K (z - algebraMap O K (digit i)) < 1)

theorem digit_read {q : ℕ} (digit : Fin q → O)
    (complete : Function.Surjective (fun i => IsLocalRing.residue O (digit i)))
    (z : K) (x : O) (hx : algebraMap O K x = z) :
    let scan := firstMatch q (digitCompare O K digit z)
    scan.steps ≤ q ∧ ∃ i, scan.value = some i ∧ IsLocalRing.residue O (digit i) = IsLocalRing.residue O x := by
  refine ⟨firstMatch_bound _ _,?_⟩
  have yes (i) : digitCompare O K digit z i = true ↔ IsLocalRing.residue O (digit i) = IsLocalRing.residue O x := by
    change decide (ValuationRing.valuation O K (z - algebraMap O K (digit i)) < 1) = true ↔ _
    rw [decide_eq_true_eq,←hx,←same_residue O K,eq_comm]
  obtain ⟨i,hi⟩ := complete (IsLocalRing.residue O x)
  obtain ⟨k,hk,hv⟩ := firstMatch_found q (digitCompare O K digit z) ⟨i,(yes i).mpr hi⟩
  exact ⟨k,hk,(yes k).mp hv⟩

end Paper7.TreeDescent.Elimination

#print axioms Paper7.TreeDescent.Elimination.digit_read
