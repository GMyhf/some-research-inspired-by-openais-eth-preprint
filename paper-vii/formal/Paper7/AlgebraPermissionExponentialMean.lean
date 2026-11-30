import Paper7.MainLayoutConcentration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Exponential moment estimates for genuine finite probability weights,
together with the algebra of uniform means used by permutation exposure. -/

namespace Paper7.PermissionExponentialMean

open Finset Real
open scoped BigOperators Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

noncomputable def expect (p f : X→ℝ) : ℝ := ∑x,p x*f x
noncomputable def avg (f:X→ℝ) : ℝ := (∑x,f x)/Fintype.card X

theorem weighted (p v : X→ℝ) (pos : ∀ x,0≤p x) (total : ∑x,p x=1)
    (mean0:expect p v=0) (a:ℝ) (ap:0<a) (bounds:∀x,|v x|≤a) (t:ℝ) :
    expect p (fun x=>exp (t*v x))≤exp (a^2*t^2/2) := by
  let l (x:X) := (a+v x)/(2*a)
  let r (x:X) := (a-v x)/(2*a)
  have den : 2*a≠0 := by positivity
  have sep (x:X) : exp (t*v x)≤l x*exp (t*a)+r x*exp (-(t*a)) := by
    have lr := abs_le.mp (bounds x)
    have lp : 0≤l x := div_nonneg (by linarith) (by positivity)
    have rp : 0≤r x := div_nonneg (by linarith) (by positivity)
    have unit : l x+r x=1 := by dsimp [l,r];field_simp;ring
    have arg : l x*(t*a)+r x*(-(t*a))=t*v x := by dsimp [l,r];field_simp;ring
    have h := convexOn_exp.2 (Set.mem_univ (t*a)) (Set.mem_univ (-(t*a))) lp rp unit
    simpa only [smul_eq_mul,arg] using h
  have avgL : ∑x,p x*l x=1/2 := by
    have id (x:X) : p x*l x=(p x*a+p x*v x)/(2*a) := by dsimp [l];ring
    simp only [id,←sum_div,sum_add_distrib,←sum_mul,total,one_mul]
    change (a+expect p v)/(2*a)=_
    rw [mean0];field_simp;simp
  have avgR : ∑x,p x*r x=1/2 := by
    have id (x:X) : p x*r x=(p x*a-p x*v x)/(2*a) := by dsimp [r];ring
    simp only [id,←sum_div,sum_sub_distrib,←sum_mul,total,one_mul]
    change (a-expect p v)/(2*a)=_
    rw [mean0];field_simp;simp
  calc
    _ ≤ ∑x,p x*(l x*exp (t*a)+r x*exp (-(t*a))) := sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (sep x) (pos x))
    _ = cosh (t*a) := by
      simp only [mul_add,←mul_assoc,sum_add_distrib,←sum_mul,avgL,avgR,cosh_eq]
      ring
    _ ≤ exp ((t*a)^2/2) := cosh_le_exp_half_sq _
    _ = _ := by congr 1;ring

theorem equiv (e:X≃Y) (f:Y→ℝ) : avg (f ∘ e)=avg f := by
  unfold avg
  simp only [Function.comp_apply,Fintype.card_congr e,e.sum_comp]

theorem prod (f:X×Y→ℝ) : avg f=avg (fun x=>avg (fun y=>f (x,y))) := by
  unfold avg
  rw [Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,←sum_div]
  ring

theorem mono {f g:X→ℝ} (h:∀x,f x≤g x) : avg f≤avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _=>h x)) (by positivity)

theorem sub (f g:X→ℝ) : avg (fun x=>f x-g x)=avg f-avg g := by
  simp [avg,sum_sub_distrib,sub_div]

theorem mul (a:ℝ) (f:X→ℝ) : avg (fun x=>a*f x)=a*avg f := by
  unfold avg
  rw [←mul_sum,mul_div_assoc]

theorem const [Nonempty X] (a:ℝ) : avg (fun _:X=>a)=a := by
  simp [avg,Fintype.card_ne_zero]

theorem uniform [Nonempty X] (v:X→ℝ) (mean0:avg v=0) (a:ℝ) (ap:0<a)
    (bounds:∀x,|v x|≤a) (t:ℝ) : avg (fun x=>exp (t*v x))≤exp (a^2*t^2/2) := by
  let p (_:X) := (Fintype.card X:ℝ)⁻¹
  have mean_eq (f:X→ℝ) : expect p f=avg f := by
    dsimp [expect,avg,p];rw [←mul_sum];ring
  rw [←mean_eq]
  exact weighted p v (by intros;dsimp [p];positivity) (by simp [p,Fintype.card_ne_zero])
    ((mean_eq v).trans mean0) a ap bounds t

#print axioms weighted
#print axioms prod
#print axioms uniform
end Paper7.PermissionExponentialMean
