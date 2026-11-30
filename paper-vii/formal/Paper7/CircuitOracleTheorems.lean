import Paper7.CircuitOracleRawWitness
import Paper7.CircuitOracleGateSize

/-! A single completed oracle in each claimed separation, with the
same acceptance, count, unique-witness and real-time lower-bound
interfaces. The constants of the deciding machine remain arbitrary. -/

namespace Paper7.CircuitLanguages.Relativized
open Filter

namespace Stage.Square
theorem real_factor (C : ℝ) : ∀ᶠ n : ℕ in atTop,C*(2:ℝ)^((n:ℝ)^(1/4:ℝ))≤(time n:ℝ) := by
  obtain ⟨K,hK⟩ := exists_nat_ge C
  have cash : C≤(2:ℝ)^K := by
    have a : K≤2^K := Nat.lt_two_pow_self.le
    exact hK.trans (by exact_mod_cast a)
  filter_upwards [eventually_ge_atTop ((128+8*K)^2)] with n large
  have margin := quarter_slack n K large
  have ex : (n:ℝ)^(1/4:ℝ)≤(Fields.root 3 n:ℝ) := by
    rw [Fields.root_exact]
    norm_num
    exact Nat.le_ceil _
  have point := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ex
  rw [Real.rpow_natCast] at point
  have clock := Nat.pow_le_pow_right (by decide : 0<2) margin
  have endBound : (2:ℝ)^(Fields.root 3 n+K)≤(time n:ℝ) := by exact_mod_cast clock
  rw [pow_add,mul_comm] at endBound
  exact (mul_le_mul cash point (Real.rpow_nonneg (by norm_num) _) (by positivity)).trans endBound
end Stage.Square

namespace Payload

def squareGrowth (n : ℕ) := 2^Stage.Square.width n

def squareRegime : Stage.Regime (scheme squareGrowth) := Stage.Square.regime _ (fun z => by
  change squareGrowth z.length≤pad squareGrowth z; unfold pad; omega)

def squareOracle := (scheme squareGrowth).oracle squareRegime.full

theorem square_exclusion (M : Machine q k) (f : ℕ→ℕ) (C : ℝ)
    (fast : ∀ᶠn in atTop,(f n:ℝ)≤C*(2:ℝ)^((n:ℝ)^(1/4:ℝ))) :
    ¬DecidesWithin M squareOracle (language squareOracle Stage.Square.width) f := by
  apply Stage.exclusion squareRegime M
  filter_upwards [fast,Stage.Square.real_factor C] with n a b
  exact_mod_cast a.trans b

theorem thin (w : ℕ→ℕ) (assumptions : Stage.Thin.Hypotheses w) :
    let g := Stage.Thin.growth w
    ∃R : Stage.Regime (scheme g),R.w=w ∧
      ∀(q k : ℕ) (M : Machine q k) (f : ℕ→ℕ),(∀ᶠn in atTop,f n≤Stage.Thin.time w n) →
      ¬DecidesWithin M ((scheme g).oracle R.full) (language ((scheme g).oracle R.full) w) f := by
  dsimp only
  let g := Stage.Thin.growth w
  let P := scheme g
  have source : ∀z,g z.length≤P.pad z := fun z => by change g z.length≤pad g z; unfold pad; omega
  obtain ⟨K,good⟩ := eventually_atTop.1 (Stage.Thin.bounds P assumptions source)
  let R : Stage.Regime P := ⟨w,Stage.Thin.descriptions,Stage.Thin.time w,K,good⟩
  exact ⟨R,rfl,fun _ _ M f bound => Stage.exclusion R M f bound⟩

end Payload
end Paper7.CircuitLanguages.Relativized
#print axioms Paper7.CircuitLanguages.Relativized.Payload.square_exclusion
#print axioms Paper7.CircuitLanguages.Relativized.Payload.thin
