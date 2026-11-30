import Paper7.AlgebraPermissionExponentialMean

/-! Conditional independent finite marks: their full product law, the
sum of their true means, and an exponential moment for their centered
total. One mark may change the statistic by at most two. -/

namespace Paper7.PermissionMarkMoment

open Finset Real PermissionExponentialMean
open scoped BigOperators Classical

variable {I O:Type} [Fintype I] [DecidableEq I] [Fintype O]
  (p:I→O→ℝ) (v:I→O→ℝ)

noncomputable def weight (s:I→O) := ∏i,p i (s i)
noncomputable def value (s:I→O) := ∑i,v i (s i)
noncomputable def means := ∑i,PermissionExponentialMean.expect (p i) (v i)

omit [DecidableEq I] [Fintype O] in
theorem positive (pos:∀i o,0≤p i o) (s:I→O) : 0≤weight p s := prod_nonneg (fun _ _=>pos ..)

theorem distribution (mass:∀i,∑o,p i o=1) : ∑s,weight p s=1 := by
  rw [←show (∑s:I→O,∏i,p i (s i))=(∑s,weight p s) from rfl,←Fintype.prod_sum]
  simp [mass]

theorem cap {X:Type} [Fintype X] (p f:X→ℝ) (pos:∀ x,0≤p x) (mass:∑x,p x=1) (b:∀x,|f x|≤1) :
    |PermissionExponentialMean.expect p f|≤1 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑x,p x*1 := sum_le_sum (fun x _=>by rw [abs_mul,abs_of_nonneg (pos x)];exact mul_le_mul_of_nonneg_left (b x) (pos x))
    _ = _ := by simpa only [mul_one] using mass

theorem one {X:Type} [Fintype X] (p f:X→ℝ) (pos:∀x,0≤p x) (mass:∑x,p x=1) (lim:∀x,|f x|≤1) (t:ℝ) :
    PermissionExponentialMean.expect p (fun x=>exp (t*(f x-PermissionExponentialMean.expect p f)))≤exp (2^2*t^2/2) := by
  have zero : PermissionExponentialMean.expect p (fun x=>f x-PermissionExponentialMean.expect p f)=0 := by
    unfold PermissionExponentialMean.expect
    simp only [mul_sub,sum_sub_distrib,←sum_mul,mass,one_mul,sub_self]
  have mean_ := cap p f pos mass lim
  exact weighted p _ pos mass zero 2 (by norm_num) (fun x=>(abs_sub ..).trans (by linarith only [lim x,mean_])) t

theorem conditional (pos:∀i o,0≤p i o) (mass:∀i,∑o,p i o=1) (lim:∀i o,|v i o|≤1) (t:ℝ) :
    PermissionExponentialMean.expect (weight p) (fun s=>exp (t*(value v s-means p v)))≤exp (Fintype.card I*2^2*t^2/2) := by
  let H (i:I) (o:O) := exp (t*(v i o-PermissionExponentialMean.expect (p i) (v i)))
  have unroll (s:I→O) : exp (t*(value v s-means p v))=∏i,H i (s i) := by
    unfold value means
    rw [←sum_sub_distrib,mul_sum,Real.exp_sum]
  have fact : PermissionExponentialMean.expect (weight p) (fun s=>exp (t*(value v s-means p v)))=
      ∏i,PermissionExponentialMean.expect (p i) (H i) := by
    simp only [PermissionExponentialMean.expect,unroll,weight,←prod_mul_distrib]
    exact (Fintype.prod_sum (fun i o=>p i o*H i o)).symm
  rw [fact]
  calc
    _ ≤ ∏_i:I,exp (2^2*t^2/2) := prod_le_prod
      (fun i _=>sum_nonneg (fun o _=>mul_nonneg (pos i o) (exp_nonneg _))) (fun i _=>one _ _ (pos i) (mass i) (lim i) t)
    _ = _ := by rw [←Real.exp_sum];simp only [sum_const,card_univ,nsmul_eq_mul];congr 1;ring

#print axioms distribution
#print axioms conditional
end Paper7.PermissionMarkMoment
