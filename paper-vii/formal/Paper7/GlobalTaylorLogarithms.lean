import Paper7.GlobalTaylorBudget
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Compare the executable binary exponents with the original real-valued
quantity J=1+log₂ Q+log₂ R. The additive constants are absolute. -/
noncomputable section
namespace Paper7.GlobalTaylor.Budget
open SharedCircuit
variable {I:Type}

def Jprice (q:ℕ) (r:ℚ):ℝ:=1+Real.logb 2 q+Real.logb 2 r

theorem size_log (n:ℕ) (pos:0<n):(n.size:ℝ)≤Real.logb 2 n+1:=by
  have sz:0<n.size:=Nat.size_pos.mpr pos
  have below:2^(n.size-1)≤n:=Nat.lt_size.mp (by omega)
  have h:=Real.logb_le_logb_of_le (by norm_num:1<(2:ℝ))
    (by positivity:0<(2:ℝ)^(n.size-1)) (by exact_mod_cast below : (2:ℝ)^(n.size-1)≤n)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one,Nat.cast_sub (by omega:1≤n.size),Nat.cast_one] at h;linarith

theorem price_comparison (q:ℕ) (r:ℚ) (hq:0<q) (hr:1≤r):
    Jprice q r≤(digits q r:ℝ)+1 ∧ (digits q r:ℝ)≤Jprice q r+2:=by
  have hrreal:1≤(r:ℝ):=by exact_mod_cast hr
  have width:=operand_width q r
  have upper {x:ℝ} {n:ℕ} (hx:0<x) (ht:x≤2^n):Real.logb 2 x≤n:=by
    have e:=Real.logb_le_logb_of_le (by norm_num:1<(2:ℝ)) hx ht
    simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num:1<(2:ℝ)),mul_one] using e
  have uq:=upper (by exact_mod_cast hq : 0<(q:ℝ)) (by exact_mod_cast width.1.le : (q:ℝ)≤2^q.size)
  have ur:=upper (by linarith:0<(r:ℝ)) (by exact_mod_cast width.2.le : (r:ℝ)≤2^(⌈r⌉₊:ℕ).size)
  have ceilpos:0<⌈r⌉₊:=Nat.ceil_pos.mpr (by linarith)
  have lowerQ:=size_log q hq;have lowerR:=size_log ⌈r⌉₊ ceilpos
  have ceilUpper:(⌈r⌉₊:ℕ)≤2*r:=by have := Nat.ceil_lt_add_one (show 0≤r by linarith);linarith
  have cap:=Real.logb_le_logb_of_le (by norm_num:1<(2:ℝ)) (by exact_mod_cast ceilpos : 0<((⌈r⌉₊:ℕ):ℝ))
    (by exact_mod_cast ceilUpper : ((⌈r⌉₊:ℕ):ℝ)≤2*(r:ℝ))
  rw [Real.logb_mul (by norm_num : (2:ℝ)≠0) (by linarith : (r:ℝ)≠0),Real.logb_self_eq_one (by norm_num)] at cap
  unfold Jprice digits;push_cast;constructor <;>linarith

theorem original_height {n:ℕ} (p:Program (Gate I) n) (B:ℕ)
    (width:∀x∈traceData p,x.num.natAbs≤2^B ∧ x.den≤2^B):
    Jprice (Q p) (R p)≤n*(4*(B:ℝ)+3)+4:=by
  have prod:=products p
  have comp:=(price_comparison (Q p) (R p) prod.1 (by unfold R;linarith [prod.2])).1
  have bound:((digits (Q p) (R p):ℕ):ℝ)≤n*(4*(B:ℝ)+3)+3:=by exact_mod_cast actual_width p B width
  linarith

theorem chosen_scale (q:ℕ) (r:ℚ) (d H b:ℕ) (hq:0<q) (hr:1≤r):
    (scale q r d H b:ℝ)≤2*((d:ℝ)+1)*(Jprice q r+2)+b+Real.logb 2 (H+1)+1:=by
  have co:=(price_comparison q r hq hr).2
  have sh:=size_log (H+1) (Nat.succ_pos _)
  have bound:((scale q r d H b:ℕ):ℝ)≤2*((d:ℝ)+1)*(digits q r:ℝ)+b+((H+1).size:ℝ):=by exact_mod_cast scale_small q r d H b hq
  push_cast at sh;nlinarith [mul_nonneg (show (0:ℝ)≤d by positivity) (sub_nonneg.mpr co)]

end Paper7.GlobalTaylor.Budget
#print axioms Paper7.GlobalTaylor.Budget.original_height
#print axioms Paper7.GlobalTaylor.Budget.chosen_scale
