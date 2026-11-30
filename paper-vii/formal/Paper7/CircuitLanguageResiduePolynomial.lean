import Paper7.CircuitLanguageResidueAcceleration
import Paper7.ReductionPowerBudgets
import Paper7.ReductionPolynomialSize

namespace Paper7.CircuitLanguages.Preparation.ResidueAcceleration
open ReductionLanguages Filter Asymptotics

theorem polynomial_small (L : Language) (bound : PolyBound (fun n=>(Sparse.slice L n).card)) : SparseDensity.Small L:=by
  obtain ⟨c,e,cap⟩:=bound
  intro η pos
  let card_:=fun n=>(Sparse.slice L n).card
  let C:=((c+1:ℕ):ℝ)
  have upper (n : ℕ) : (card_ n:ℝ)≤C*((n:ℝ)+1)^e*(2:ℝ)^(0:ℝ):=by
    rw [Real.rpow_zero,mul_one]
    dsimp only [C,card_]
    exact_mod_cast (cap n).trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
  have logs:=price_power (cost:=card_) η pos (constant_power 0 η pos) C e (by dsimp [C];exact_mod_cast (Nat.succ_le_succ (Nat.zero_le c)))
    (Eventually.of_forall (fun _=>le_rfl)) (Eventually.of_forall upper)
  filter_upwards [logarithm_to_power η logs] with n h
  exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity : (0:ℝ)<(card_ n:ℝ)+1)).mpr h

theorem polynomial (W : WeakNP) (L : Language) (member : NP L) (bound : PolyBound (fun n=>(Sparse.slice L n).card)) : Strong L:=
  strong W L member (polynomial_small L bound)

end Paper7.CircuitLanguages.Preparation.ResidueAcceleration
#print axioms Paper7.CircuitLanguages.Preparation.ResidueAcceleration.polynomial

