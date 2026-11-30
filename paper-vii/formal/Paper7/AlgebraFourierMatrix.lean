import Paper7.AlgebraFourierProtocol
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators

/-! Exact row orthogonality implies the signed rectangle estimate used
by arbitrary Bob-local outputs. -/

namespace Paper7.FourierMatrix

open scoped BigOperators ComplexConjugate

theorem energy {X Y : Type*} [Fintype Y] [DecidableEq X] (F : X→Y→ℂ)
    (orth : ∀x z, ∑y,F x y*conj (F z y)=if x=z then (Fintype.card Y:ℂ) else 0)
    (A : Finset X) :
    (∑y,‖∑x∈A,F x y‖^2)=(Fintype.card Y:ℝ)*A.card := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_sum,
    Finset.sum_mul,Finset.mul_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [Finset.sum_comm]
  calc
    _ = ∑x∈A,∑z∈A,∑y,F z y*conj (F x y) := by
      apply Finset.sum_congr rfl
      intro x _; rw [Finset.sum_comm]
    _ = _ := by simp [orth,mul_comm]

theorem rectangle {X Y : Type*} [Fintype Y] [DecidableEq X] (F : X→Y→ℂ)
    (orth : ∀x z, ∑y,F x y*conj (F z y)=if x=z then (Fintype.card Y:ℂ) else 0)
    (ξ : ℂ) (hξ : ‖ξ‖=1) (b : Y→Bool) (A : Finset X) (B : Finset Y) :
    |FourierProtocol.corr (fun x y => (ξ*F x y).im) (fun _ => b) A B|≤
      Real.sqrt ((Fintype.card Y:ℝ)*A.card*B.card) := by
  classical
  let g (y : Y) := ∑x∈A,F x y
  have hsum : FourierProtocol.corr (fun x y => (ξ*F x y).im) (fun _ => b) A B =
      ∑y∈B,FourierProtocol.sign (b y)*(ξ*g y).im := by
    dsimp only [FourierProtocol.corr,g]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum,Complex.im_sum,Finset.mul_sum]
  have hs (y : Y) : |FourierProtocol.sign (b y)*(ξ*g y).im|≤‖g y‖ := by
    rw [abs_mul]
    have hb : |FourierProtocol.sign (b y)|=1 := by cases b y <;> norm_num [FourierProtocol.sign]
    rw [hb,one_mul]
    simpa only [norm_mul,hξ,one_mul] using Complex.abs_im_le_norm (ξ*g y)
  have hc : (∑y∈B,‖g y‖)^2≤(B.card:ℝ)*(∑y∈B,‖g y‖^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun y => ‖g y‖)
  have he : (∑y∈B,‖g y‖^2)≤(Fintype.card Y:ℝ)*A.card := by
    rw [←energy F orth A]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun y _ => hs y)).trans ?_)
  apply Real.le_sqrt_of_sq_le
  exact hc.trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by ring))

#print axioms energy
#print axioms rectangle

end Paper7.FourierMatrix
