import T2ModeMachineGroupingRate
import ModeVisitExactGrouping

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Filter
open SharpETH.Compact.T2ModeMachine (groups groups_eq_manuscript)

def measuredVisitBits (n K : Nat) := Nat.clog 2 (K+1)*(groups n*groups n)

/-- The exact rectangular machine visits 2^width cells (including
invalid words); its additive setup and every per-iteration polynomial
term are retained. Callback time is bounded but not assumed equal
across different inputs or modes. -/
theorem absorb_actual_rectangular_time (width e leaf setup overhead localFactor T : Nat)
    (width_le : width ≤ e) (local_le : T ≤ localFactor*2^leaf) :
    setup + 2^width*(overhead+T) ≤ (setup+overhead+localFactor)*2^(e+leaf) := by
  have one_leaf : 1 ≤ 2^leaf := Nat.one_le_pow _ _ (by decide)
  have one_all : 1 ≤ 2^(e+leaf) := Nat.one_le_pow _ _ (by decide)
  have charge : overhead+T ≤ (overhead+localFactor)*2^leaf := by
    rw [Nat.add_mul]
    exact Nat.add_le_add ((Nat.mul_one overhead).symm.le.trans
      (Nat.mul_le_mul_left _ one_leaf)) local_le
  have pre : setup ≤ setup*2^(e+leaf) :=
    (Nat.mul_one setup).symm.le.trans (Nat.mul_le_mul_left _ one_all)
  have scans : 2^width*(overhead+T) ≤ (overhead+localFactor)*2^(e+leaf) := by
    calc
      _ ≤ 2^e*((overhead+localFactor)*2^leaf) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) width_le) charge
      _ = _ := by rw [pow_add]; ac_rfl
  simpa only [Nat.add_mul,Nat.add_assoc] using Nat.add_le_add pre scans

/-- Instantiate the general numerical bound with the actual branch
controller's two framing calls and its exact search tariff. -/
theorem absorb_actual_branch_time (width e leaf I O L A B C S f T : Nat)
    (width_le : width ≤ e) (callback : T ≤ f*2^leaf) :
    I+1+(S+2^width*(116*(L+1)+28*(A+1+C+B+T)))+1+O ≤
      (I+1+S+1+O+(116*(L+1)+28*(A+1+C+B))+28*f)*2^(e+leaf) := by
  have h : 28*T ≤ (28*f)*2^leaf := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 28 callback
  have abs := absorb_actual_rectangular_time width e leaf (I+1+S+1+O)
    (116*(L+1)+28*(A+1+C+B)) (28*f) (28*T) width_le h
  rw [Nat.mul_add 28 (A+1+C+B) T]
  convert abs using 1; ac_rfl

/-- The measured K has polynomial radix whenever the physically
retained row count has a polynomial envelope. This accommodates
general rather than only fixed density. -/
theorem measured_radix_of_rows (k C a n m : Nat)
    (rows : m ≤ C*n^a) (threshold : k*(C+2)+1 ≤ n) :
    k*(m+2*n)+1 ≤ n^(max a 1+1) := by
  let r := max a 1
  have pos : 0<n := by omega
  have hn : n ≤ n^r := by
    calc
      n = n^1 := (Nat.pow_one _).symm
      _ ≤ n^r := Nat.pow_le_pow_right pos (le_max_right _ _)
  have hm : m ≤ C*n^r :=
    rows.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left _ _)))
  have one : 1 ≤ n^r := Nat.one_le_pow _ _ pos
  calc
    _ ≤ k*(C*n^r+2*n^r)+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.add_le_add hm (Nat.mul_le_mul_left _ hn))) _
    _ = (k*(C+2))*n^r+1 := by ring
    _ ≤ (k*(C+2)+1)*n^r := by
      rw [Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add_left one _
    _ ≤ n^(r+1) := by
      rw [pow_succ, Nat.mul_comm (n^r) n]
      exact Nat.mul_le_mul_right _ threshold

/-- The rectangular exponent uses the real physically measured J, not
an ideal J^2 without the ceilings or only the accepted-mode count. -/
theorem eventually_measured_mode_exponent (p : Nat) :
    ∀ᶠ n : Nat in atTop, ∀ K : Nat, (K : ℝ)+1 ≤ (n : ℝ)^p →
      (measuredVisitBits n K : ℝ) ≤
        (4*((p : ℝ)+1)) * ((n : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ))) := by
  have e := SharpETH.ModeBudget.eventually_manuscript_mode_integer_exponent p
  have h := tendsto_natCast_atTop_atTop.eventually e
  filter_upwards [h] with n hn
  intro K hk
  simpa only [measuredVisitBits,groups_eq_manuscript] using hn K hk

#print axioms absorb_actual_rectangular_time
#print axioms absorb_actual_branch_time
#print axioms measured_radix_of_rows
#print axioms eventually_measured_mode_exponent

/-- The rectangular visit count multiplies time, never live space. -/
theorem absorb_actual_branch_space (I O S A B C W : Nat) :
    max (max I (S+16*max A (C+(B+W)))) O ≤ I+O+S+16*(A+C+B+W) := by
  have inner : max A (C+(B+W)) ≤ A+C+B+W := max_le (by omega) (by omega)
  have spent := Nat.mul_le_mul_left 16 inner
  exact max_le (max_le (by omega) (by omega)) (by omega)

theorem eventually_measured_mode_exponent_of_rows (k C a : Nat) :
    ∀ᶠ n : Nat in atTop, ∀ m : Nat, m ≤ C*n^a →
      (measuredVisitBits n (k*(m+2*n)) : ℝ) ≤
        (4*(((max a 1 + 1 : Nat) : ℝ)+1)) *
          ((n : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ))) := by
  filter_upwards [eventually_measured_mode_exponent (max a 1+1),
    eventually_ge_atTop (k*(C+2)+1)] with n rate threshold
  intro m hm
  have tail := measured_radix_of_rows k C a n m hm threshold
  have e := rate (k*(m+2*n)) (by exact_mod_cast tail)
  exact e

#print axioms absorb_actual_branch_space
#print axioms eventually_measured_mode_exponent_of_rows

/-- Separate the logarithm of the ordinary polynomial envelope from
both the actual visit-width and the expensive callback exponent. -/
theorem absorb_multiplier_charge (total factor p e leaf : Nat)
    (cost : total ≤ factor*2^(e+leaf)) (prefactor : factor ≤ 2^p) :
    total ≤ 2^(p+e+leaf) := by
  rw [Nat.add_assoc,pow_add 2 p (e+leaf)]
  exact cost.trans (Nat.mul_le_mul_right _ prefactor)

theorem eventually_branch_visit_plus_eval_exponent (k C a : Nat) (B : ℝ) :
    ∀ᶠ n : Nat in atTop, ∀ m leaf : Nat, m ≤ C*n^a →
      (leaf : ℝ) ≤ B*((n : ℝ)/Real.sqrt (Real.logb 2 (n : ℝ))) →
      ((measuredVisitBits n (k*(m+2*n))+leaf : Nat) : ℝ) ≤
        (4*(((max a 1 + 1 : Nat) : ℝ)+1)+B) *
          ((n : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ))) := by
  filter_upwards [eventually_measured_mode_exponent_of_rows k C a] with n rate
  intro m leaf rows callback
  rw [Nat.cast_add,add_mul]
  exact add_le_add (rate m rows) callback

#print axioms absorb_multiplier_charge
#print axioms eventually_branch_visit_plus_eval_exponent
end SharpETH.Compact.ModeTraversal