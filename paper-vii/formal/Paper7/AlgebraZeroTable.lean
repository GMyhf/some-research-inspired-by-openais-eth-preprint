import Paper7.AlgebraBalancedWires
import Paper7.AlgebraHermitePole

/-! The all-zero local table monomial has coefficient exactly one in
the full weighted deformation. This detects the negative valuation in
an actual unsummed Hermite contribution. -/

namespace Paper7.NativeZeroTable

open BalancedFactors Finset MvPolynomial NativePole
open scoped BigOperators

variable {V E K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Field K]
local notation "bits" => (fun _ : E=>2)
local notation "flags" => (E→Bool→Fin 2)

noncomputable def rowWeight (W : E→E→K) (x : flags) :=
  ∏e: E,let s:=∑f: E,if x f true=1 then W e f else 0
       if x e false=1 then s else 1-s

noncomputable def allTables (p : E→Bool→V) (W : E→E→K) (legal : V→flags→Prop) [∀v x,Decidable (legal v x)] :
    MvPolynomial (SlotVar p bits) K :=
  ∑x:flags,C (rowWeight W x)*(if ∀v,legal v x then ∏v:V,X (chosen p bits x v) else 0)

noncomputable def zeroSlot (p : E→Bool→V) :=
  selection (chosen p bits (fun _ _=>0)) univ

/-- Real port assignments are independent on the two sides, and every
vertex has an independent raw slot. Only their all-zero assignment can
hit this monomial. This holds for every public coupling matrix. -/
theorem unit_coeff (p : E→Bool→V) (W : E→E→K) (legal : V→flags→Prop) [∀v x,Decidable (legal v x)]
    (zeroLegal : ∀v,legal v (fun _ _=>0)) : coeff (zeroSlot p) (allTables p W legal)=1 := by
  classical
  let z:flags := fun _ _=>0
  rw [allTables,coeff_sum,sum_eq_single z]
  · rw [if_pos zeroLegal,←mono_selection (K:=K) _ univ,coeff_C_mul,coeff_monomial,if_pos (show selection (chosen p bits z) univ=zeroSlot p from rfl),mul_one]
    simp [rowWeight,z]
  · intro x _ hx
    by_cases allowed : ∀v,legal v x
    · rw [if_pos allowed,←mono_selection (K:=K) _ univ,coeff_C_mul,coeff_monomial,if_neg,mul_zero]
      exact fun e=>hx (selections_injective p bits e)
    · rw [if_neg allowed,mul_zero,coeff_zero]
  · simp

theorem actual_pole_coefficient {a h u : ℕ} (ha : 0<a) (hh : 0<h) (hu : 0<u)
    (t : FinitePrecision.Word (a+1)) (odd : Odd (NativeCauchy.gap t ((2^a:ℕ):FinitePrecision.Word (a+1))))
    (p : E→Bool→V) (W : E→E→ℚ) (legal : V→flags→Prop) [∀v x,Decidable (legal v x)]
    (zeroLegal : ∀v,legal v (fun _ _=>0)) :
    padicValRat 2 (coeff (zeroSlot p) (C (originMultiplier ((2^a:ℕ):FinitePrecision.Word (a+1)) t h u)*allTables p W legal))<0 := by
  rw [coeff_C_mul,unit_coeff p W legal zeroLegal,mul_one]
  exact actual_odd_pole ha hh hu t odd

#print axioms unit_coeff
#print axioms actual_pole_coefficient

end Paper7.NativeZeroTable
