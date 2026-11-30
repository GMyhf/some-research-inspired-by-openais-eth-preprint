import Paper7.AlgebraCoordinateMass
import Paper7.AlgebraSourceSampling
import WeightedHybrid

/-! Exact pushforward of the true permission population by one
layout, followed by the full-label dominated product variance for
all signed sums of centered coordinate cuts. -/

namespace Paper7.WordMoments
open Finset MainAverage BangCore SourceUnions
open scoped Classical BigOperators
variable {E W I A:Type} [Fintype E] [Nonempty E] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] [DecidableEq A]

noncomputable def mass (word:E→W) (w:W):ℚ:=(size word w:ℚ)/Fintype.card E

omit [Nonempty E] in
theorem push (word:E→W) (f:W→ℚ):mean (fun p=>f (word p))=∑w,mass word w*f w:=by
  let eq:=Equiv.sigmaFiberEquiv word
  have re:(∑z:Σw:W,{e:E //word e=w},f z.1)=∑p,f (word p):=by
    calc
      _=∑z:Σw:W,{e:E //word e=w},f (word (eq z)):=by
        apply sum_congr rfl;rintro ⟨w,⟨e,he⟩⟩ _;exact congrArg f he.symm
      _=_:=eq.sum_comp (fun p=>f (word p))
  unfold mean;rw [←re,Fintype.sum_sigma,Finset.sum_div]
  apply sum_congr rfl;intro w _
  simp only [sum_const,card_univ,nsmul_eq_mul,mass,size];ring

theorem probability (word:E→W):∑w,mass word w=1:=by
  have e:=push word (fun _=>1);simpa [mean_const] using e.symm

theorem dominance [Nonempty W] (word:E→W) (C:ℕ) (cap:∀w,Fintype.card W*size word w≤C*Fintype.card E) (w:W):
    mass word w≤C*ProductVariance.uniformWeight W:=by
  change (size word w:ℚ)/Fintype.card E≤C*(Fintype.card W:ℚ)⁻¹
  rw [←div_eq_mul_inv]
  apply (div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)).mpr
  exact_mod_cast (by simpa [Nat.mul_comm (Fintype.card W)] using cap w)

def one (a:Bool):ℚ:=a.toNat
noncomputable def centered (word:E→I→A) (cut:I→A→Bool) (i:I) (e:E):ℚ:=
  one (cut i (word e i))-mean (fun p=>one (cut i (word p i)))

theorem moment (word:E→I→A) (cut:I→A→Bool) (C:ℕ)
    (cap:∀w,Fintype.card (I→A)*size word w≤C*Fintype.card E) (eps:I→Bool):
    mean (fun p=>signedTotal (centered word cut) eps p ^2)≤(C:ℚ)*Fintype.card I:=by
  let v:=fun i a=>one (cut i a)
  let f:=ProductVariance.centeredCoordinate (mass word) (id:I→I) v
  have cen(i:I)(p:E):centered word cut i p=f i (word p):=by
    unfold centered
    rw [push word (fun w=>one (cut i (w i)))]
    rfl
  have same(p:E):signedTotal (centered word cut) eps p=signedTotal f eps (word p):=by
    unfold signedTotal;apply sum_congr rfl;intro i _;rw [cen]
  simp_rw [same]
  rw [push word (fun w=>signedTotal f eps w^2)]
  have h:=ProductVariance.signed_centered_coordinate_moment (mass word) (id:I→I) v C (probability word)
    (by positivity) (dominance word C cap) (fun i a=>by dsimp [v,one];cases cut i a <;> norm_num) eps
  have idSize (i:I):ProductVariance.coordinateCount (id:I→I) i=1:=by
    change (univ.filter (fun j:I=>j=i)).card=1
    rw [show (univ.filter (fun j:I=>j=i))={i} by ext j;simp,card_singleton]
  simpa only [idSize,Nat.cast_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] using h

omit [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] [DecidableEq A] in
theorem center_zero (word:E→I→A) (cut:I→A→Bool) (i:I):mean (centered word cut i)=0:=by
  unfold centered;rw [mean_sub,mean_const,sub_self]

omit [Nonempty E] [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] [DecidableEq A] in
theorem bounded (word:E→I→A) (cut:I→A→Bool) (i:I)
    (lo:(1:ℚ)/10≤mean (fun p=>one (cut i (word p i)))) (hi:mean (fun p=>one (cut i (word p i)))≤9/10) (p:E):
    1/10≤|centered word cut i p| ∧ |centered word cut i p|≤1:=by
  let μ:=mean (fun p=>one (cut i (word p i)))
  change (1:ℚ)/10≤|one (cut i (word p i))-μ| ∧ |one (cut i (word p i))-μ|≤1
  change (1:ℚ)/10≤μ at lo;change μ≤9/10 at hi
  cases h:cut i (word p i)
  · simp only [one,Bool.toNat_false,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (by linarith:0≤μ)]
    exact ⟨lo,by linarith⟩
  · simp only [one,Bool.toNat_true,Nat.cast_one,abs_of_nonneg (by linarith:0≤1-μ)]
    constructor <;> linarith

#print axioms push
#print axioms dominance
#print axioms moment
#print axioms center_zero
#print axioms bounded
end Paper7.WordMoments
