import Paper7.CircuitLanguagePaddingPrinter
import Paper7.ReductionPowerBudgets

/-! Compose a strong solver for the padded language with the actual
original-input zero-padding printer. The target exponent is chosen
after the fixed polynomial height and desired original exponent. -/
namespace Paper7.CircuitLanguages.Preparation.Padded
open ReductionLanguages Filter Asymptotics

theorem poly_small {P : ℕ→ℕ} (h : PolyBound P) (ε : ℝ) (pos : 0<ε) :
    ∀ᶠn : ℕ in atTop,(P n:ℝ)+1≤(2:ℝ)^((n:ℝ)^ε) := by
  obtain ⟨c,d,bound⟩:=h
  apply logarithm_to_power
  apply price_power ε pos (rate:=fun _=>0) (by simp) ((c:ℝ)+1) d (by have := Nat.cast_nonneg (α:=ℝ) c; linarith) (Eventually.of_forall (fun _=>le_rfl))
  apply Eventually.of_forall
  intro n
  simp only [Real.rpow_zero,mul_one]
  have b : (P n:ℝ)≤(c:ℝ)*((n:ℝ)+1)^d:=by exact_mod_cast bound n
  exact b.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem heights (k : ℕ) : Tendsto (Padding.height k) atTop atTop := tendsto_atTop.2
  (fun b=>(eventually_ge_atTop b).mono (fun n hn=>hn.trans (Padding.width_le_height k n)))

noncomputable def power (k : ℕ) (ε : ℝ) := ε/(2*((k+1:ℕ):ℝ))
theorem power_pos (k : ℕ) (ε : ℝ) (h : 0<ε) : 0<power k ε:=by unfold power;positivity
theorem rescaled (k n : ℕ) (le : 2≤n) (ε : ℝ) (pos : 0<ε) :
    (Padding.height k n:ℝ)^(power k ε)≤(n:ℝ)^ε := by
  have e : (((k+1:ℕ):ℝ))*power k ε=ε/2:=by
    unfold power;field_simp
  have size : n+2≤n^2:=by nlinarith
  have cmp:=Real.rpow_le_rpow (by positivity : (0:ℝ)≤n+2)
    (show (n:ℝ)+2≤(n:ℝ)^2 by exact_mod_cast size) (show 0≤ε/2 by linarith)
  have src : (Padding.height k n:ℝ)^power k ε=((n:ℝ)+2)^(ε/2) := by
    simp only [Padding.height,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : (0:ℝ)≤n+2),e]
  rw [src]
  apply cmp.trans_eq
  rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1;norm_num;ring

theorem pulls (k : ℕ) (L : Language) (strong : Strong (Padding.language k L)) : Strong L := by
  intro ε pos
  obtain ⟨S,T,C,solver,one,small⟩:=strong (power k ε) (power_pos k ε pos)
  let R:=fun n=>total k n+1+T (Padding.height k n)
  let M:=call (warm (program k)) (Relativized.Counter.port 13) S
  have called_:=preimage (printer k) solver (W:=T) (L:=fun n=>T (Padding.height k n)) (fun _=>le_rfl)
  refine ⟨M,R,C+1,?_,by linarith,?_⟩
  · intro x
    obtain ⟨t,le,ok,val⟩:=called_ x
    exact ⟨t,le,ok,val.trans (Padding.source_iff k L x)⟩
  · filter_upwards [poly_small (polynomial k) ε pos,(heights k).eventually small,eventually_ge_atTop 2] with n prep price enough
    have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (rescaled k n enough ε pos)
    have query:=price.trans (mul_le_mul_of_nonneg_left h (by linarith))
    change ((total k n+1+T (Padding.height k n):ℕ):ℝ)≤_
    push_cast
    nlinarith only [prep,query]

end Paper7.CircuitLanguages.Preparation.Padded
#print axioms Paper7.CircuitLanguages.Preparation.Padded.pulls
