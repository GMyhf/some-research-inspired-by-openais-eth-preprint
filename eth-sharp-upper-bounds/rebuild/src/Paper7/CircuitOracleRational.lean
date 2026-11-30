import Paper7.CircuitOracleProbeBound

/-! The source's rational power clock is calculated using natural
integer powers and a bounded exact root search. Its real exponent
law feeds the proved raw-probe recurrence. -/

namespace Paper7.CircuitLanguages.Relativized.Probes

structure Exponent where
  numerator : ℕ
  denominator : ℕ
  positive : 0<numerator
  proper : numerator<denominator

namespace Exponent
variable (a : Exponent)

noncomputable def alpha := (a.numerator:ℝ)/a.denominator
noncomputable def beta := (a.denominator:ℝ)/a.numerator

theorem signs : 0<a.alpha ∧ a.alpha<1 ∧ 0<a.beta := by
  have n : (0:ℝ)<a.numerator := by exact_mod_cast a.positive
  have d : (a.numerator:ℝ)<a.denominator := by exact_mod_cast a.proper
  have b := n.trans d
  exact ⟨div_pos n b,(div_lt_one b).mpr d,div_pos b n⟩

theorem product : a.alpha*a.beta=1 := by
  have n : (a.numerator:ℝ)≠0 := by exact_mod_cast a.positive.ne'
  have d : (a.denominator:ℝ)≠0 := by exact_mod_cast (a.positive.trans a.proper).ne'
  unfold alpha beta
  field_simp

def ticks (w : ℕ) := Fields.root (a.denominator-1) (w^a.numerator)

theorem rounded (w : ℕ) : a.ticks w=⌈(w:ℝ)^a.alpha⌉₊ := by
  rw [ticks,Fields.root_exact,Nat.sub_add_cancel (a.positive.trans a.proper)]
  congr 1
  push_cast
  rw [←Real.rpow_natCast (w:ℝ) a.numerator,←Real.rpow_mul (Nat.cast_nonneg _)]
  rfl

theorem original_width (w : ℕ) : (w:ℝ)≤(a.ticks w:ℝ)^a.beta := by
  have lower : (w:ℝ)^a.alpha≤a.ticks w := by rw [a.rounded]; exact Nat.le_ceil _
  have powered := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) lower a.signs.2.2.le
  rw [←Real.rpow_mul (Nat.cast_nonneg _),a.product,Real.rpow_one] at powered
  exact powered

theorem probes (q : Word) :
    (Depth.bound ((CircuitScheme.scheme a.ticks).expand q):ℝ)≤
      (2:ℝ)^potential a.beta (logSize q.length) :=
  expanded a.ticks a.beta a.signs.2.2 a.original_width q

end Exponent
end Paper7.CircuitLanguages.Relativized.Probes
#print axioms Paper7.CircuitLanguages.Relativized.Probes.Exponent.probes
