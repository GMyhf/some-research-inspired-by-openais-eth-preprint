import SharpFixedDensityEndpoint

set_option autoImplicit false
noncomputable section
namespace SharpETH.Fixed.ConcreteNative
open CanonicalDispatch CodeNormalization SharpETH.Ordinary
open scoped Classical

/-- For finite exceptional sizes even a fully dense canonical formula
satisfies one uniform fixed-density cap. The zero-variable input has
an explicit zero route; the cap is only needed on the charged hard branch. -/
theorem finite_small_clause_density (i : CanonicalDispatch.Input)
    (small : i.n < 20) :
    easyRows i.rows = false → (i.F.card : ℝ) ≤ ((2^38 : Nat) : ℝ) * i.n := by
  intro h
  have npos := hard_n_positive i h
  have count : i.F.card ≤ 2^(2*i.n) := by
    calc
      _ ≤ Fintype.card (Finset (Fin i.n × Bool)) := Finset.card_le_univ _
      _ = _ := by rw [Fintype.card_finset,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm]
  have bound : i.F.card ≤ 2^38 * i.n :=
    (count.trans (Nat.pow_le_pow_right (by decide) (by omega))).trans
      (Nat.le_mul_of_pos_right _ npos)
  exact_mod_cast bound

#print axioms finite_small_clause_density
end SharpETH.Fixed.ConcreteNative


