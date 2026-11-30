import Paper7.AlgebraPositiveCost
import Mathlib.Data.Real.Basic

/-! Original lifting/adversary §5: a common positive-input law, arbitrary
nonnegative real cut weights, and the stated conditional weighted charge
principle. The protocol trees are actual deterministic binary-message
protocols on the two genuine cut projections of the same Hamiltonian
availability input. -/
namespace Paper7.GlobalWeightedCuts
open scoped BigOperators Classical
open Finset

noncomputable def average {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑a,f a)/(Fintype.card Ω:ℝ)

theorem mono {Ω : Type} [Fintype Ω] {f g : Ω → ℝ} (point : ∀a,f a≤g a) :
    average f≤average g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun a _ => point a)) (Nat.cast_nonneg _)

theorem scale {Ω : Type} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    average (fun a => c*f a)=c*average f := by
  unfold average
  rw [←mul_sum,mul_div_assoc]

theorem add {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) :
    average (fun a => f a+g a)=average f+average g := by
  simp [average,sum_add_distrib,add_div]

theorem const {Ω : Type} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    average (fun _ : Ω => c)=c := by
  simp [average,Fintype.card_ne_zero,nsmul_eq_mul]

theorem sum {Ω I : Type} [Fintype Ω] [Fintype I] (f : Ω → I → ℝ) :
    average (fun a => ∑i,f a i)=∑i,average (fun a => f a i) := by
  unfold average
  rw [sum_comm,sum_div]

theorem rational {Ω : Type} [Fintype Ω] (f : Ω → ℚ) :
    (MainAverage.mean f:ℝ)=average (fun a => (f a:ℝ)) := by
  simp [MainAverage.mean,average]

theorem weighted_charge {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I]
    (w u lower : I → ℝ) (nonneg : ∀i,0≤w i) (D : ℝ)
    (transcript J : Ω → I → ℝ) (T : Ω → ℝ)
    (information : ∀i,lower i≤average (fun a => transcript a i))
    (simulation : ∀a i,transcript a i≤J a i+u i)
    (charge : ∀a,∑i,w i*J a i≤D*T a) :
    ∑i,w i*(lower i-u i)≤D*average T := by
  have per (i) : lower i-u i≤average (fun a => J a i) := by
    have h := (information i).trans (mono (fun a => simulation a i))
    rw [add,const] at h
    linarith
  calc
    _ ≤ ∑i,w i*average (fun a => J a i) := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (per i) (nonneg i))
    _ = average (fun a => ∑i,w i*J a i) := by rw [sum]; simp_rw [scale]
    _ ≤ average (fun a => D*T a) := mono charge
    _ = D*average T := scale D T

open PositiveProtocol PositiveRectangles TourSampling

/-- The coefficient c_* can be taken to be 1/26 for N=n+1≥4096.
The exact common law is uniform over the same Cycle n at every cut. -/
theorem original {n : ℕ} {I : Type} [Fintype I]
    (C : I → Arc n → Bool) (P : I → Protocol n)
    (correct : ∀i p q,(P i).eval (localData (C i) true p) (localData (C i) false q)=true ↔
      Accept (localData (C i) true p) (localData (C i) false q))
    (large : 4096≤n+1)
    (lo : ∀i,(1:ℚ)/3≤MainAverage.mean (colorWeight (C i)))
    (hi : ∀i,MainAverage.mean (colorWeight (C i))≤2/3)
    (w u : I → ℝ) (nonneg : ∀i,0≤w i) (D : ℝ)
    (J : Cycle n → I → ℝ) (T : Cycle n → ℝ)
    (simulation : ∀a i,(time (C i) (P i) a:ℝ)≤J a i+u i)
    (charge : ∀a,∑i,w i*J a i≤D*T a) :
    ∑i,w i*(((n+1:ℕ):ℝ)/26-u i)≤D*average T := by
  letI : Nonempty (Cycle n) := ⟨sampled 1⟩
  apply weighted_charge w u (fun _ => ((n+1:ℕ):ℝ)/26) nonneg D
    (fun a i => (time (C i) (P i) a:ℝ)) J T ?_ simulation charge
  intro i
  have h := PositiveProtocol.expectation (C i) (P i) (correct i) large (lo i) (hi i)
  have cast : (((n+1:ℕ):ℚ)/26:ℝ)≤(MainAverage.mean (fun a : Cycle n => (time (C i) (P i) a:ℚ)):ℝ) := by
    exact_mod_cast h
  rw [rational] at cast
  simpa using cast

/-- A caller can discharge the charge premise from its actual event
sequence. Correlations between cuts require no independence premise. -/
theorem from_steps {Ω I : Type} [Fintype I] (w : I → ℝ) (D : ℝ)
    (steps : Ω → ℕ) (event : (a : Ω) → Fin (steps a) → I → ℝ)
    (per_step : ∀a t,∑i,w i*event a t i≤D) :
    ∀a,∑i,w i*(∑t,event a t i)≤D*(steps a:ℝ) := by
  intro a
  simp_rw [mul_sum]
  rw [sum_comm]
  have h := sum_le_sum (s:=univ) (fun t _ => per_step a t)
  simpa [mul_comm] using h

#print axioms weighted_charge
#print axioms original
#print axioms from_steps
end Paper7.GlobalWeightedCuts
