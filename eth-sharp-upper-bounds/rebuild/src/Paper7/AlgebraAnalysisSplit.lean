import Paper7.AlgebraSwitchWitness
import BangCore

/-! The analysis partition selects precisely one of each block's two
live arcs for the matrix row. Its imbalance is proved simultaneously
on all cuts by a finite biased rounding distribution built explicitly
out of the original signs and an extra fair bit. -/

namespace Paper7.AnalysisSplit
open Finset MainAverage SourceSampling BangCore
open scoped Classical BigOperators

variable {Q J:Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype J]

def vec (X Y:Q→J→Bool) (q:Q) (j:J) : ℚ := (X q j).toNat-(Y q j).toNat

def sample (X Y:Q→J→Bool) (e:Q→Bool) (j:J) (v:Q×Bool) :=
  if X v.1 j=Y v.1 j then v.2 else if X v.1 j then e v.1 else !(e v.1)

omit [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype J] in
theorem fair (X Y:Q→J→Bool) (e:Q→Bool) (j:J) (q:Q) :
    (∑b:Bool,bitSign (sample X Y e j (q,b)))=2*(bitSign (e q)*vec X Y q j) := by
  cases a:X q j <;> cases c:Y q j <;> cases d:e q <;> norm_num [sample,bitSign,vec,Fintype.sum_bool,a,c,d]

omit [DecidableEq Q] [Fintype J] in
theorem bias (X Y:Q→J→Bool) (e:Q→Bool) (j:J) :
    mean (fun b:Q×Bool=>bitSign (sample X Y e j b))=signedTotal (vec X Y) e j/Fintype.card Q := by
  rw [mean,Fintype.sum_prod_type];simp only [fair,←mul_sum,signedTotal,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  have nn:(Fintype.card Q:ℚ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem mean_scale {Z:Type} [Fintype Z] (x:ℚ) (f:Z→ℚ) :
    mean (fun z=>x*f z)=x*mean f := by unfold mean;rw [←mul_sum];ring

def crossings (X Y:Q→J→Bool) (q:Q) := Fintype.card {j:J //X q j≠Y q j}

omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
theorem norm_counts (X Y:Q→J→Bool) (q:Q) : qnorm (vec X Y q)=crossings X Y q := by
  rw [qnorm,crossings,←sum_indicator_card]
  apply sum_congr rfl;intro j _
  cases a:X q j <;> cases b:Y q j <;> norm_num [indicator,vec,a,b]

omit [DecidableEq Q] in
theorem mean_projection (X Y:Q→J→Bool) (e:Q→Bool) (q:Q) :
    (∑j,mean (fun b:Q×Bool=>vec X Y q j*bitSign (sample X Y e j b)))=
      dot (vec X Y q) (signedTotal (vec X Y) e)/Fintype.card Q := by
  simp_rw [mean_scale,bias,mul_div_assoc']
  rw [dot,sum_div]

set_option maxHeartbeats 1800000 in
omit [DecidableEq Q] in
theorem rounded (X Y:Q→J→Bool) (e:Q→Bool) :
    ∃δ:J→Bool,∀q,(dot (vec X Y q) (bitSign ∘ δ)-
      dot (vec X Y q) (signedTotal (vec X Y) e)/Fintype.card Q)^2≤Fintype.card Q*Fintype.card J := by
  let g:Q→J→Q×Bool→ℚ:=fun q j b=>vec X Y q j*bitSign (sample X Y e j b)
  have bound (q j b):|g q j b|≤1 := by
    rcases b with ⟨i,r⟩
    cases a:X q j <;> cases c:Y q j <;> cases d:sample X Y e j (i,r) <;> norm_num [g,vec,bitSign,a,c,d]
  let err:(J→Q×Bool)→Q→ℚ:=fun z q=>(∑j,(g q j (z j)-mean (g q j)))^2
  have var(q:Q):mean (fun z=>err z q)≤Fintype.card J:=by
    apply (variance (g q)).le.trans
    calc
      _≤∑_j:J,(1:ℚ)^2 := sum_le_sum fun j _=>by simpa only [mean_uniform] using
        ProductVariance.uniform_variance_le_square (g q j) 1 (bound q j)
      _=_ := by simp
  obtain ⟨z,h⟩:=exists_le_mean (fun z:J→Q×Bool=>∑q,err z q)
  refine ⟨fun j=>sample X Y e j (z j),fun q=>?_⟩
  have eq:err z q=(dot (vec X Y q) (bitSign ∘ fun j=>sample X Y e j (z j))-
      dot (vec X Y q) (signedTotal (vec X Y) e)/Fintype.card Q)^2 := by
    unfold err;rw [Finset.sum_sub_distrib,←mean_projection];rfl
  rw [←eq]
  calc
    _≤∑i:Q,err z i := single_le_sum (f:=err z) (fun _ _=>sq_nonneg _) (mem_univ q)
    _≤_ := h
    _=_ := mean_sum _
    _≤∑_i:Q,(Fintype.card J:ℚ) := sum_le_sum fun i _=>var i
    _=_ := by simp

theorem margin (X Y:Q→J→Bool) (d:ℕ)
    (eps:∀q,(2:ℚ)*d*Fintype.card Q≤crossings X Y q)
    (noise:(Fintype.card Q:ℚ)*Fintype.card J≤(d:ℚ)^2) :
    ∃δ:J→Bool,∀q,(d:ℚ)≤|dot (vec X Y q) (bitSign ∘ δ)| := by
  obtain ⟨e,large⟩:=exists_simultaneous_signed_dot (vec X Y)
  obtain ⟨δ,all⟩:=rounded X Y e
  have pos:(0:ℚ)<Fintype.card Q:=by exact_mod_cast Fintype.card_pos
  refine ⟨δ,fun q=>?_⟩
  have hh:=large q;rw [norm_counts] at hh
  let A:=dot (vec X Y q) (bitSign ∘ δ)
  let B:=dot (vec X Y q) (signedTotal (vec X Y) e)/Fintype.card Q
  have diff:|A-B|≤d:=abs_le_of_sq_le_sq ((all q).trans noise) (Nat.cast_nonneg _)
  have both:=abs_le.mp diff
  have gap:2*(d:ℚ)≤bitSign (e q)*B := by
    rw [show bitSign (e q)*B=(bitSign (e q)*dot (vec X Y q) (signedTotal (vec X Y) e))/Fintype.card Q by dsimp [B];ring]
    apply (le_div_iff₀ pos).mpr
    exact (eps q).trans hh
  change (d:ℚ)≤|A|
  rcases h:e q
  · rw [bitSign,h] at gap
    exact (show (d:ℚ)≤-A by simp at gap;linarith only [gap,both.2]).trans (neg_le_abs _)
  · rw [bitSign,h] at gap
    exact (show (d:ℚ)≤A by simp at gap;linarith only [gap,both.1]).trans (le_abs_self _)

#print axioms bias
#print axioms norm_counts
#print axioms rounded
#print axioms margin
end Paper7.AnalysisSplit
