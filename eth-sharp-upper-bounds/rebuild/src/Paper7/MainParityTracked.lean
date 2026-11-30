import Paper7.MainParityPrinted
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators

/-! The shared V records the total 2-adic order across all printed equations.
The final coefficient-sum is linear and is applied after the product. -/

namespace Paper7.MainParity
open scoped BigOperators Polynomial
open Polynomial

noncomputable def track (d : ℕ) (y : ℤ) : ℤ[X] :=
  ∑ j∈Finset.range (d+1), monomial j ((digit (printed d) j).eval y*(h.eval y)^j)

theorem track_coeff (d : ℕ) (y : ℤ) (j : ℕ) :
    (track d y).coeff j=if j<d+1 then (digit (printed d) j).eval y*(h.eval y)^j else 0 := by
  simp [track,finset_sum_coeff,coeff_monomial]

def Scaled (p : ℤ[X]) := ∀ j, (2:ℤ)^j∣p.coeff j

theorem track_scaled (d : ℕ) (y : ℤ) : Scaled (track d y) := by
  intro j
  rw [track_coeff]
  split
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (h_even y) _) _
  · exact dvd_zero _

theorem scaled_one : Scaled 1 := by
  intro j
  cases j <;> simp [coeff_one]

theorem scaled_mul {p q : ℤ[X]} (hp : Scaled p) (hq : Scaled q) : Scaled (p*q) := by
  intro j
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro s hs
  rw [← Finset.mem_antidiagonal.mp hs,pow_add]
  exact mul_dvd_mul (hp _) (hq _)

theorem scaled_product {F : Type} (f : F→ℤ[X]) (s : Finset F) (h : ∀i∈s,Scaled (f i)) :
    Scaled (∏ i∈s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using scaled_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact scaled_mul (h i (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem track_eval (d : ℕ) (y : ℤ) : (track d y).eval 1=(printed d).eval y := by
  rw [track,eval_finset_sum]
  have hh := congrArg (eval y) (printed_digit_reconstruct d)
  simpa only [eval_finset_sum,eval_mul,eval_pow,eval_monomial,one_pow,mul_one] using hh

def retain (ell : ℕ) (p : ℤ[X]) : ℤ := ∑ j∈Finset.range ell, p.coeff j

theorem retain_eq_mod (d : ℕ) (p : ℤ[X]) :
    retain (d+1) p=(p %ₘ (X:ℤ[X])^(d+1)).eval 1 := by
  let Q := p %ₘ (X:ℤ[X])^(d+1)
  by_cases hz : Q=0
  · have hz' (j : ℕ) (hj:j<d+1) : p.coeff j=0 := by
      have eq := congrArg (fun q : ℤ[X] => q.coeff j) hz
      simpa [Q,modByMonic_eq_sub_mul_div p (monic_X_pow _),coeff_X_pow_mul',Nat.not_le.mpr hj] using eq
    rw [show p %ₘ (X:ℤ[X])^(d+1)=0 from hz,eval_zero]
    exact Finset.sum_eq_zero (fun j hj => hz' j (Finset.mem_range.mp hj))
  · have hQ : Q.natDegree<d+1 := (natDegree_lt_iff_degree_lt hz).mpr (by
      simpa only [degree_X_pow] using degree_modByMonic_lt p (monic_X_pow (d+1)))
    change retain (d+1) p=Q.eval 1
    rw [eval_eq_sum_range' hQ]
    apply Finset.sum_congr rfl
    intro j hj
    simp [Q,modByMonic_eq_sub_mul_div p (monic_X_pow _),coeff_X_pow_mul',Nat.not_le.mpr (Finset.mem_range.mp hj)]

theorem mod_sum {I : Type} (s : Finset I) {f g : I→ℤ} {m:ℤ}
    (h : ∀i∈s, f i ≡ g i [ZMOD m]) : ∑ i∈s, f i ≡ ∑ i∈s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem mod_prod {I : Type} (s : Finset I) {f g : I→ℤ} {m:ℤ}
    (h : ∀i∈s, f i ≡ g i [ZMOD m]) : ∏ i∈s, f i ≡ ∏ i∈s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem retain_mod (ell : ℕ) (p : ℤ[X]) (scaled : Scaled p) : retain ell p ≡ p.eval 1 [ZMOD (2:ℤ)^ell] := by
  classical
  have low : retain ell p = ∑ j∈p.support, if j<ell then p.coeff j else 0 := by
    unfold retain
    rw [← Finset.sum_filter]
    apply Finset.sum_subset_zero_on_sdiff (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) _ (fun _ _ => rfl) |>.symm
    intro j hj
    have hp : j∉p.support := fun hs => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hs,Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1⟩)
    exact notMem_support_iff.mp hp
  have ev : p.eval 1=∑ j∈p.support, p.coeff j := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    simp [eval_finset_sum]
  rw [low,ev]
  apply mod_sum
  intro j _
  split
  · exact Int.ModEq.refl _
  · rename_i hj
    exact (Int.modEq_zero_iff_dvd.mpr ((pow_dvd_pow _ (Nat.le_of_not_gt hj)).trans (scaled j))).symm

theorem tracked_equations {F : Type} [Fintype F] (d : ℕ) (y : F→ℤ) :
    retain (d+1) (∏ i, track d (y i)) ≡ ∏ i, (if 2∣y i then 1 else 0) [ZMOD (2:ℤ)^(d+1)] := by
  apply (retain_mod _ _ (scaled_product _ _ (fun i _ => track_scaled d (y i)))).trans
  rw [eval_prod]
  simp only [track_eval]
  exact mod_prod _ (fun i _ => modular_value d (y i))

end Paper7.MainParity

#print axioms Paper7.MainParity.track_eval
#print axioms Paper7.MainParity.retain_eq_mod
#print axioms Paper7.MainParity.tracked_equations
