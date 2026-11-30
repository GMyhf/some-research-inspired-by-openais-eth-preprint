import Paper7.AlgebraPermissionExponentialTail
import Paper7.AlgebraPermissionMarkedDraw

/-! Apply the exponential law to the exact sampled physical copy indices
and orientation probabilities. Compare its actual permutation expectation
to the independent original-owner formula, including the O(k/N) error. -/

namespace Paper7.PermissionPhysicalConcentration

open Equiv Finset Real DrawLaw TourSampling PairBias PermissionExponentialMean PermissionJointMoment
open PermissionMarkedDraw
open scoped BigOperators Classical

variable {N k : ℕ} {J E Q : Type} [Fintype J] [Nonempty J] [Fintype E] [Fintype Q]
  (e : Live N J ≃ E) (β:E→ℚ) (v:Q→E×E→Bool→ℚ)

noncomputable def probability (_i:Fin k) (a:End4↪Fin N) (m:PairRounding.Option J) : ℝ :=
  PairRounding.measure (β ∘ e) (DrawLaw.split a) m

def output (q:Q) (_i:Fin k) (a:End4↪Fin N) (m:PairRounding.Option J) : ℝ :=
  draw e v q (DrawLaw.split a) m

omit [Fintype E] in
theorem nonnegative (bb:∀x,|β x|≤1) (i:Fin k) (a:End4↪Fin N) (m:PairRounding.Option J) :
    0≤probability e β i a m := by
  apply Rat.cast_nonneg.mpr
  exact mul_nonneg (by unfold CommonBias.mu;positivity)
    (PairRounding.prob_nonneg _ (inc_cap (β ∘ e) (fun z=>bb (e z)) _) _)

omit [Fintype E] in
theorem normalized (i:Fin k) (a:End4↪Fin N) : ∑m,probability e β i a m=1 := by
  unfold probability
  exact_mod_cast PairRounding.mass (β ∘ e) (DrawLaw.split a)

omit [Fintype J] [Nonempty J] [Fintype E] [Fintype Q] in
theorem bounded (good : ∀q p o,|v q p o|≤1) (q:Q) (i:Fin k) (a:End4↪Fin N) (m:PairRounding.Option J) :
    |output e v q i a m|≤1 := by
  change |((v q _ m.2 :ℚ):ℝ)|≤1
  exact_mod_cast good q _ _

theorem averaged {A:Type} [Fintype A] (f:A→ℚ) :
    avg (fun a=>(f a:ℝ))=(MainAverage.mean f:ℝ) := by
  unfold avg MainAverage.mean
  push_cast
  rfl

omit [Nonempty J] [Fintype E] [Fintype Q] in
theorem sample_mean (fit:6*k≤N) (q:Q) : average fit (probability e β) (output e v q) =
    ((k:ℝ)*(MainAverage.mean (fun a:End4↪Fin N=>read e β v q (DrawLaw.split a)):ℚ)) := by
  let G (a:End4↪Fin N) := read e β v q (DrawLaw.split a)
  have each (σ:Perm (Fin N)) (i:Fin k) :
      PermissionExponentialMean.expect (local_ fit (probability e β) σ i) (local_ fit (output e v q) σ i) =
      (BlockSpread.value fit G i σ:ℝ) := by
    change (∑m,(↑(PairRounding.measure (β ∘ e) _ m):ℝ)*(draw e v q _ m:ℚ))=_
    exact_mod_cast mark_law e β v q (DrawLaw.split (project (BlockSpread.actual fit i) σ))
  unfold average PermissionMarkMoment.means
  simp only [each,←Rat.cast_sum]
  rw [averaged,MainAverage.mean_sum]
  simp only [BlockSpread.avg,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Rat.cast_mul,Rat.cast_natCast]
  rfl

omit [Fintype Q] in
theorem estimate (fit:6*k≤N) (bb:∀x,|β x|≤1) (good:∀q p o,|v q p o|≤1) (large:8≤N) (q:Q) :
    |average fit (probability e β) (output e v q)-k*(MainAverage.mean (orient β v q):ℚ)|≤8*k/N := by
  rw [sample_mean]
  have orig := sample e β v bb good large q
  have comp : |((MainAverage.mean (fun a:End4↪Fin N=>read e β v q (DrawLaw.split a)):ℚ):ℝ)-
      ((MainAverage.mean (orient β v q):ℚ):ℝ)|≤8/N := by
    have H := (Rat.cast_le (K:=ℝ)).mpr orig
    push_cast at H
    exact H
  rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)]
  exact (mul_le_mul_of_nonneg_left comp (Nat.cast_nonneg _)).trans_eq (by ring)

theorem common (fit:6*k≤N) (bb:∀x,|β x|≤1) (good:∀q p o,|v q p o|≤1) (large:8≤N)
    (r:Q→ℝ) (pos:∀q,0≤r q) (room:(∑q,2*exp (-((r q)^2)/(40*N)))<1) :
    ∃σ : Perm (Fin N), ∃m : Fin k→PairRounding.Option J, ∀q,
      |((∑i,draw e v q (DrawLaw.split (project (BlockSpread.actual fit i) σ)) (m i)):ℚ)-
        (k:ℝ)*(MainAverage.mean (orient β v q):ℚ)| < r q+8*k/N := by
  obtain ⟨σ,m,h⟩ := PermissionExponentialTail.common fit (probability e β) (output e v)
    (nonnegative e β bb) (normalized e β) (bounded e v good) (by omega) r pos room
  refine ⟨σ,m,fun q=>?_⟩
  let W := statistic fit (output e v q) σ m
  let T := average fit (probability e β) (output e v q)
  let A : ℝ := k*(MainAverage.mean (orient β v q):ℚ)
  have val : ((∑i,draw e v q (DrawLaw.split (project (BlockSpread.actual fit i) σ)) (m i):ℚ):ℝ)=W := by
    simp only [Rat.cast_sum];rfl
  rw [val]
  change |W-A|<_
  exact (abs_sub_le W T A).trans_lt (add_lt_add_of_lt_of_le (h q) (estimate e β v fit bb good large q))

#print axioms normalized
#print axioms sample_mean
#print axioms estimate
#print axioms common
end Paper7.PermissionPhysicalConcentration
