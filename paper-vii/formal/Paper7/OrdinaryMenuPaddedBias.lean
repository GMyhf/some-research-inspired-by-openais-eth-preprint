import Paper7.AlgebraCommonBias
import Paper7.AlgebraRouteBias
/-! The padded MAIN incidence count may increase by a fixed factor. Scale
the centered physical-word covariance by this actual density constant
before running the shared-bias construction on both near-balanced cuts. -/
namespace Paper7.OrdinaryMenuCore
open Finset MainAverage WordMoments BangCore SourceUnions CommonBias
open scoped Classical BigOperators
variable {E I J A B:Type} [Fintype E] [Nonempty E]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
theorem simultaneous (C:ℕ) (wordL:E→I→A) (wordR:E→J→B) (left:I→A→Bool) (right:J→B→Bool)
    (capL:∀w,Fintype.card (I→A)*size wordL w≤C*Fintype.card E)
    (capR:∀w,Fintype.card (J→B)*size wordR w≤C*Fintype.card E)
    (loL:∀i,(1:ℚ)/10≤mean (fun p=>one (left i (wordL p i)))) (hiL:∀i,mean (fun p=>one (left i (wordL p i)))≤9/10)
    (loR:∀j,(1:ℚ)/10≤mean (fun p=>one (right j (wordR p j)))) (hiR:∀j,mean (fun p=>one (right j (wordR p j)))≤9/10):
    ∃β:E→ℚ,(∀p,|β p|≤1) ∧
      (∀i,3*scale (C*Fintype.card I)/1600≤|mean (fun p=>β p*centered wordL left i p)|) ∧
      ∀j,3*scale (C*Fintype.card J)/1600≤|mean (fun p=>β p*centered wordR right j p)|:=by
  let f:I⊕J→E→ℚ:=Sum.elim (centered wordL left) (centered wordR right)
  let w:I⊕J→ℚ:=Sum.elim (fun _=>scale (C*Fintype.card I)) (fun _=>scale (C*Fintype.card J))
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
      scale (C*Fintype.card I)*g e+scale (C*Fintype.card J)*h e:=by
      unfold signedTotal;rw [Fintype.sum_sum_type]
      exact congrArg₂ (·+·) (epsSum _ _ _ _) (epsSum _ _ _ _)
    simp_rw [combine]
    have L:=scaled_moment (C*Fintype.card I) g ((moment wordL left C capL _).trans (by push_cast; nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℚ) C) (Nat.cast_nonneg (α:=ℚ) (Fintype.card I))]))
    have R:=scaled_moment (C*Fintype.card J) h ((moment wordR right C capR _).trans (by push_cast; nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℚ) C) (Nat.cast_nonneg (α:=ℚ) (Fintype.card J))]))
    have z:=WeightedHybrid.combined_moment (fun _:E=>mu E) _ _ _ _ (fun _=>by unfold mu;positivity) L R
    exact z.trans (by norm_num)
  obtain ⟨β,hβ,cor⟩:=WeightedHybrid.weighted_correlation (fun _:E=>mu E) f w (1/100)
    (fun _=>by unfold mu;positivity) (fun i=>by cases i <;> apply scale_pos) (fun i=>by cases i <;> apply scale_unit)
    (fun i p=>(bounds i p).2) second budget
  refine ⟨β,hβ,?_,?_⟩
  · intro i;have h:=cor (Sum.inl i)
    rw [show (∑e,mu E*β e*f (Sum.inl i) e)=mean (fun p=>β p*centered wordL left i p) by simp_rw [mul_assoc];exact avg _] at h
    change 3*(1/100)*scale (C*Fintype.card I)/16≤_ at h
    linarith only [h]
  · intro j;have h:=cor (Sum.inr j)
    rw [show (∑e,mu E*β e*f (Sum.inr j) e)=mean (fun p=>β p*centered wordR right j p) by simp_rw [mul_assoc];exact avg _] at h
    change 3*(1/100)*scale (C*Fintype.card J)/16≤_ at h
    linarith only [h]

end Paper7.OrdinaryMenuCore
#print axioms Paper7.OrdinaryMenuCore.simultaneous
