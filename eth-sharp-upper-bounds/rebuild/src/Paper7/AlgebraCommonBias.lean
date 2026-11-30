import Paper7.AlgebraWordMoments
import Mathlib.Data.Nat.Sqrt

/-! One bounded bias on the actual shared permission population has
a simultaneous inverse-square-root covariance at the separate widths
of the two full-label source layouts. -/

namespace Paper7.CommonBias
open Finset MainAverage WordMoments BangCore SourceUnions
open scoped Classical BigOperators
variable {E I J A B:Type} [Fintype E] [Nonempty E]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]

noncomputable def mu (E:Type) [Fintype E]:ℚ:=(Fintype.card E:ℚ)⁻¹
omit [Nonempty E] in
theorem avg (g:E→ℚ):(∑p,mu E*g p)=mean g:=by rw [←mul_sum,mean,mu];ring

def scale (k:ℕ):ℚ:=1/(200*(k.sqrt+1:ℕ))
theorem scale_pos (k:ℕ):0<scale k:=by unfold scale;positivity
theorem scale_unit (k:ℕ):scale k≤1:=by
  unfold scale;apply (div_le_iff₀ (by positivity)).mpr;push_cast;linarith [Nat.cast_nonneg (α:=ℚ) k.sqrt]

theorem scale_sq (k:ℕ):(scale k)^2*(38*k)≤1/500:=by
  let t:ℚ:=(k.sqrt+1:ℕ)
  have ht:0<t:=by dsimp [t];positivity
  have ksq:(k:ℚ)≤t^2:=by dsimp only [t];exact_mod_cast (Nat.le_succ k).trans (Nat.succ_le_succ_sqrt' k)
  change (1/(200*t))^2*(38*k)≤1/500
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul]
  apply (div_le_iff₀ (by positivity)).mpr;nlinarith only [ksq,sq_nonneg t]

omit [Nonempty E] in
theorem scaled_moment (k:ℕ) (g:E→ℚ) (budget:mean (fun e=>(g e)^2)≤38*k):
    (∑e,mu E*(scale k*g e)^2)≤1/500:=by
  rw [avg]
  simp_rw [mul_pow];rw [AnalysisSplit.mean_scale]
  exact (mul_le_mul_of_nonneg_left budget (sq_nonneg _)).trans (scale_sq k)

omit [Fintype E] [Nonempty E] [DecidableEq I] in
theorem epsSum (v:I→E→ℚ) (w:ℚ) (eps:I→Bool) (e:E):
    signedTotal (fun i p=>w*v i p) eps e=w*signedTotal v eps e:=by
  unfold signedTotal;rw [mul_sum];apply sum_congr rfl;intro i _;ring

theorem simultaneous (wordL:E→I→A) (wordR:E→J→B) (left:I→A→Bool) (right:J→B→Bool)
    (capL:∀w,Fintype.card (I→A)*size wordL w≤38*Fintype.card E)
    (capR:∀w,Fintype.card (J→B)*size wordR w≤38*Fintype.card E)
    (loL:∀i,(1:ℚ)/10≤mean (fun p=>one (left i (wordL p i)))) (hiL:∀i,mean (fun p=>one (left i (wordL p i)))≤9/10)
    (loR:∀j,(1:ℚ)/10≤mean (fun p=>one (right j (wordR p j)))) (hiR:∀j,mean (fun p=>one (right j (wordR p j)))≤9/10):
    ∃β:E→ℚ,(∀p,|β p|≤1) ∧
      (∀i,3*scale (Fintype.card I)/1600≤|mean (fun p=>β p*centered wordL left i p)|) ∧
      ∀j,3*scale (Fintype.card J)/1600≤|mean (fun p=>β p*centered wordR right j p)|:=by
  let f:I⊕J→E→ℚ:=Sum.elim (centered wordL left) (centered wordR right)
  let w:I⊕J→ℚ:=Sum.elim (fun _=>scale (Fintype.card I)) (fun _=>scale (Fintype.card J))
  have bounds(i:I⊕J)(p:E):(1:ℚ)/10≤|f i p| ∧ |f i p|≤1:=by
    cases i with
    | inl i=>exact bounded wordL left i (loL i) (hiL i) p
    | inr j=>exact bounded wordR right j (loR j) (hiR j) p
  have second(i:I⊕J):(1:ℚ)/100≤∑e,mu E*f i e^2:=by
    rw [avg,←mean_const (Ω:=E) (1/100:ℚ)]
    apply mean_mono;intro e;have z:=(bounds i e).1
    have h:((1:ℚ)/10)^2≤|f i e|^2:=(sq_le_sq₀ (by norm_num) (abs_nonneg _)).mpr z
    simpa [sq_abs] using h
  have budget(eps:I⊕J→Bool):(∑e,mu E*(signedTotal (fun i e=>w i*f i e) eps e)^2)≤1/100:=by
    let g:=signedTotal (centered wordL left) (fun i=>eps (.inl i))
    let h:=signedTotal (centered wordR right) (fun j=>eps (.inr j))
    have combine(e:E):signedTotal (fun i e=>w i*f i e) eps e=
      scale (Fintype.card I)*g e+scale (Fintype.card J)*h e:=by
      unfold signedTotal;rw [Fintype.sum_sum_type]
      exact congrArg₂ (·+·) (epsSum _ _ _ _) (epsSum _ _ _ _)
    simp_rw [combine]
    have L:=scaled_moment (Fintype.card I) g (moment wordL left 38 capL _)
    have R:=scaled_moment (Fintype.card J) h (moment wordR right 38 capR _)
    have z:=WeightedHybrid.combined_moment (fun _:E=>mu E) _ _ _ _ (fun _=>by unfold mu;positivity) L R
    exact z.trans (by norm_num)
  obtain ⟨β,hβ,cor⟩:=WeightedHybrid.weighted_correlation (fun _:E=>mu E) f w (1/100)
    (fun _=>by unfold mu;positivity) (fun i=>by cases i <;> apply scale_pos) (fun i=>by cases i <;> apply scale_unit)
    (fun i p=>(bounds i p).2) second budget
  refine ⟨β,hβ,?_,?_⟩
  · intro i;have h:=cor (Sum.inl i)
    rw [show (∑e,mu E*β e*f (Sum.inl i) e)=mean (fun p=>β p*centered wordL left i p) by simp_rw [mul_assoc];exact avg _] at h
    change 3*(1/100)*scale (Fintype.card I)/16≤_ at h
    linarith only [h]
  · intro j;have h:=cor (Sum.inr j)
    rw [show (∑e,mu E*β e*f (Sum.inr j) e)=mean (fun p=>β p*centered wordR right j p) by simp_rw [mul_assoc];exact avg _] at h
    change 3*(1/100)*scale (Fintype.card J)/16≤_ at h
    linarith only [h]

#print axioms scale_sq
#print axioms scaled_moment
#print axioms simultaneous
end Paper7.CommonBias
