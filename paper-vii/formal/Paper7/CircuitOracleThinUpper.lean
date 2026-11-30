import Paper7.CircuitOracleThinEnvelope

/-! The width program and the final decision procedure are fixed
before choosing a precision exponent. The single original-input
clock has logarithm below every positive power of the original
length on all sufficiently large lengths. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinQuery
open ReductionLanguages Filter

theorem subpower {w : ℕ→ℕ} (h : Stage.Thin.Hypotheses w) (c K : ℕ) (ε : ℝ) (pos : 0<ε) :
    ∀ᶠn : ℕ in atTop,(K*(ThinInput.value w c n+1):ℕ)≤(n:ℝ)^ε := by
  let v (n : ℕ):=n+c+2
  have vt : Tendsto v atTop atTop := tendsto_atTop.2 (fun b=>(eventually_ge_atTop b).mono (fun n hn=>by dsimp [v];omega))
  have tight:=vt.eventually (h.subpower (ε/4) (by linarith))
  have growth:=(tendsto_rpow_atTop (show 0<ε/2 by linarith)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tight,growth.eventually_ge_atTop (2*(K:ℝ)),eventually_ge_atTop (c+4)] with n small enough large
  have sq : v n≤n^2 := by dsimp [v];nlinarith
  have cast : (v n:ℝ)≤(n:ℝ)^2 := by exact_mod_cast sq
  have compare:=Real.rpow_le_rpow (Nat.cast_nonneg (v n)) cast (show 0≤ε/4 by linarith)
  have eq : ((n:ℝ)^2)^(ε/4)=(n:ℝ)^(ε/2) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num;ring_nf
  rw [eq] at compare
  have W : (ThinInput.value w c n:ℝ)≤(n:ℝ)^(ε/2) := small.trans compare
  have one : (1:ℝ)≤(n:ℝ)^(ε/2) := Real.one_le_rpow (by exact_mod_cast (show 1≤n by omega)) (by linarith)
  have price : (K:ℝ)*((ThinInput.value w c n:ℝ)+1)≤(n:ℝ)^(ε/2)*(n:ℝ)^(ε/2) := by
    calc
      (K:ℝ)*((ThinInput.value w c n:ℝ)+1) ≤ (K:ℝ)*((n:ℝ)^(ε/2)+(n:ℝ)^(ε/2)) :=
        mul_le_mul_of_nonneg_left (add_le_add W one) (Nat.cast_nonneg _)
      _ = (2*(K:ℝ))*(n:ℝ)^(ε/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right enough (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  change ((K*(ThinInput.value w c n+1):ℕ):ℝ)≤_
  push_cast
  rw [←Real.rpow_add (by exact_mod_cast (show 0<n by omega)),show ε/2+ε/2=ε by ring] at price
  exact price

theorem uniform (h : Stage.Thin.Hypotheses w) (H : WidthMachine.Computes w) (m : Payload.Program) :
    let F:=total H (SquareMachine.lead m none).length m.2.2.2
    (∀r : Raw→Bool,let A:=(Payload.scheme (Stage.Thin.growth w)).oracle r
      DecidesWithin (machine H m none) A (fun x=>0<m.2.2.1.count A 0 (m.2.2.1.main.initial x) (Payload.clock m x.1)) F) ∧
    ∀ε : ℝ,0<ε → ∀ᶠn : ℕ in atTop,(F n:ℝ)≤(2:ℝ)^((n:ℝ)^ε) := by
  dsimp only
  refine ⟨decision H m,?_⟩
  obtain ⟨K,upper⟩:=absorbs h H (SquareMachine.lead m none).length m.2.2.2
  intro ε pos
  filter_upwards [upper,subpower h (SquareMachine.lead m none).length K ε pos] with n small exponent
  have inequality:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) exponent
  rw [Real.rpow_natCast] at inequality
  exact le_trans (by exact_mod_cast small) inequality

end Paper7.CircuitLanguages.Relativized.Counter.ThinQuery
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinQuery.uniform
