import ProductVariance
import Paper7.MainLayoutAverage
import Paper7.AlgebraFixedSwitch

/-! Simultaneous representative sampling on the actual independent
permissions. Both margins are derived from the populations of physical
copies and one common per-arc choice. -/

namespace Paper7.SourceSampling

open MainAverage Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {E J Q:Type} [Fintype E] [Fintype J] [Fintype Q] [Nonempty J]

theorem mean_uniform {X:Type} [Fintype X] (f:X→ℚ) : mean f=ProductVariance.uniformMean f := by
  simp only [mean,ProductVariance.uniformMean,ProductVariance.uniformWeight,div_eq_mul_inv,mul_comm]

theorem variance (f:E→J→ℚ) :
    mean (fun x:E→J=>(∑e,(f e (x e)-mean (f e)))^2)=
      ∑e,mean (fun j=>(f e j-mean (f e))^2) := by
  simp only [mean_uniform];exact ProductVariance.uniform_product_variance f

def live (cut:Q→E→J→Bool) (q:Q) (x:E→J) : ℚ := ∑e,(cut q e (x e)).toNat
def population (cut:Q→E→J→Bool) (q:Q) : ℚ := ∑e,∑j,(cut q e j).toNat
def target (cut:Q→E→J→Bool) (q:Q) := population cut q / Fintype.card J

omit [Fintype Q] [Nonempty J] in
theorem mean_count (cut:Q→E→J→Bool) (q:Q) :
    target cut q=∑e,mean (fun j=>((cut q e j).toNat:ℚ)) := by
  rw [target,population,Finset.sum_div];rfl

theorem bernoulli_variance (g:J→Bool) :
    mean (fun j=>((g j).toNat-mean (fun z=>((g z).toNat:ℚ)))^2)≤1/4 := by
  let f:=fun j=>((g j).toNat:ℚ)-1/2
  have bound (j:J):|f j|≤1/2:=by cases h:g j <;> norm_num [f,h]
  have h:=ProductVariance.uniform_variance_le_square f (1/2) bound
  simp only [←mean_uniform] at h
  have mf:mean f=mean (fun j=>((g j).toNat:ℚ))-1/2 := by rw [show f=(fun j=>((g j).toNat:ℚ))-(fun _=>1/2) from rfl];exact (mean_sub _ _).trans (by rw [mean_const])
  simp only [mf,f,sub_sub_sub_cancel_right] at h
  norm_num at h ⊢
  exact h

omit [Fintype Q] in
theorem centered_count (cut:Q→E→J→Bool) (q:Q) :
    mean (fun x=>(live cut q x-target cut q)^2)≤Fintype.card E/4 := by
  simp only [live,mean_count,←Finset.sum_sub_distrib]
  rw [variance (fun e j=>((cut q e j).toNat:ℚ))]
  calc
    _≤∑_e:E,(1/4:ℚ) := sum_le_sum fun e _=>bernoulli_variance (cut q e)
    _=_ := by simp;ring

theorem representatives (cut:Q→E→J→Bool) : ∃x:E→J,∀q,
    (live cut q x-target cut q)^2≤Fintype.card Q*Fintype.card E/4 := by
  classical
  obtain ⟨x,hx⟩:=exists_le_mean (fun x:E→J=>∑q,(live cut q x-target cut q)^2)
  refine ⟨x,fun q=>?_⟩
  calc
    _≤∑s:Q,(live cut s x-target cut s)^2 := single_le_sum (f:=fun s:Q=>(live cut s x-target cut s)^2) (fun _ _=>sq_nonneg _) (mem_univ q)
    _≤_ := hx
    _=∑s:Q,mean (fun z=>(live cut s z-target cut s)^2) := mean_sum _
    _≤∑_s:Q,(Fintype.card E:ℚ)/4 := sum_le_sum (fun s _=>centered_count cut s)
    _=_ := by simp;ring

theorem both_margins (cut:Q→E→J→Bool)
    (lo:∀q,(Fintype.card E:ℚ)*Fintype.card J/10≤population cut q)
    (hi:∀q,population cut q≤9*Fintype.card E*Fintype.card J/10)
    (room:100*Fintype.card Q≤Fintype.card E) :
    ∃x:E→J,∀q,(Fintype.card E:ℚ)/20≤live cut q x ∧ live cut q x≤19*Fintype.card E/20 := by
  obtain ⟨x,h⟩:=representatives cut
  refine ⟨x,fun q=>?_⟩
  have jp:(0:ℚ)<Fintype.card J:=by exact_mod_cast Fintype.card_pos
  have ep:(0:ℚ)≤Fintype.card E:=by positivity
  have low:(Fintype.card E:ℚ)/10≤target cut q:=by apply (le_div_iff₀ jp).mpr;linarith only [lo q]
  have high:target cut q≤9*Fintype.card E/10:=by apply (div_le_iff₀ jp).mpr;linarith only [hi q]
  have room':(100:ℚ)*Fintype.card Q≤Fintype.card E:=by exact_mod_cast room
  have cap:(live cut q x-target cut q)^2≤((Fintype.card E:ℚ)/20)^2:=by nlinarith only [h q,mul_nonneg ep (sub_nonneg.mpr room')]
  have ab:=abs_le_of_sq_le_sq cap (show 0≤(Fintype.card E:ℚ)/20 by positivity)
  have two:=abs_le.mp ab
  constructor <;> linarith only [two.1,two.2,low,high]

#print axioms variance
#print axioms bernoulli_variance
#print axioms representatives
#print axioms both_margins

end Paper7.SourceSampling
