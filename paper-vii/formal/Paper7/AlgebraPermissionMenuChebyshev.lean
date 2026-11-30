import Paper7.AlgebraPermissionMenuVariance

/-! The original second-moment proof on the explicit permutation and
independently marked physical copies. The variance of a signed menu
coordinate is bounded linearly in the number of sampled blocks. -/
namespace Paper7.PermissionMenuChebyshev
open Finset Equiv DrawLaw TourSampling PermissionMarkedDraw PermissionPhysicalConcentration
  PermissionMarkMoment PermissionExponentialMean PermissionJointMoment
open scoped BigOperators Classical

variable {N k:ℕ} {J E Q:Type} [Fintype J] [Nonempty J] [Fintype E] [Fintype Q]
  (e:PairBias.Live N J≃E) (β:E→ℚ)(v:Q→E×E→Bool→ℚ)(bb:∀x,|β x|≤1)(good:∀q p o,|v q p o|≤1)
  (fit:6*k≤N)(large:8≤N)(q:Q)

omit [Fintype E] [Fintype Q] [Nonempty J] in
theorem local_mean (σ:Perm (Fin N)):
    means (local_ fit (probability e β) σ) (local_ fit (output e v q) σ)=
      ((∑i,BlockSpread.value fit (fun a=>PermissionMarkedDraw.read e β v q (DrawLaw.split a)) i σ:ℚ):ℝ):=by
  unfold means;push_cast;apply sum_congr rfl
  intro i _
  change (∑m,(↑(PairRounding.measure (β ∘ e) _ m):ℝ)*(draw e v q _ m:ℚ))=_
  exact_mod_cast mark_law e β v q (DrawLaw.split (project (BlockSpread.actual fit i) σ))

include bb good large in
omit [Fintype E] [Fintype Q] in
theorem variance:
    let p:=probability (k:=k) e β;let V:=output (k:=k) e v q
    law fit p (fun σ s=>(statistic fit V σ s-average fit p V)^2)≤68*k:=by
  let p:=probability (k:=k) e β;let V:=output (k:=k) e v q;let A:=average fit p V
  let M(σ:Perm (Fin N)):=means (local_ fit p σ) (local_ fit V σ)
  let markError(σ:Perm (Fin N))(s:Fin k→PairRounding.Option J):=(statistic fit V σ s-M σ)^2
  let permError(σ:Perm (Fin N))(_s:Fin k→PairRounding.Option J):=(M σ-A)^2
  have mark: law fit p markError≤k:=by
    refine (PermissionExponentialMean.mono (g:=fun _=>(k:ℝ)) (fun σ=>?_)).trans_eq (PermissionExponentialMean.const _)
    exact PermissionMenuVariance.conditional _ _ (fun i=>nonnegative e β bb i _) (fun i=>normalized e β i _) (fun i=>PermissionPhysicalConcentration.bounded e v good q i _)
  let K(a:End4↪Fin N):=PermissionMarkedDraw.read e β v q (DrawLaw.split a)
  have req(σ:Perm (Fin N)):PermissionExponentialMean.expect (weight (local_ fit p σ)) (permError σ)=
      (((∑i,BlockSpread.value fit K i σ)-k*MainAverage.mean K)^2:ℚ):=by
    have mass:=distribution (local_ fit p σ) (fun i=>normalized e β i _)
    change (∑s,weight (local_ fit p σ) s*(M σ-A)^2)=_
    rw [←sum_mul,mass,one_mul,show M σ=_ from local_mean e β v fit q σ,show A=_ from sample_mean e β v fit q]
    push_cast;rfl
  have cap(a:End4↪Fin N):|K a|≤1:=mean_abs _ _ (fun js=>PermissionMarkedDraw.bounded β v bb good q _)
  have perm:law fit p permError≤33*k:=by
    unfold law;simp only [req];rw [averaged]
    exact_mod_cast BlockSpread.spread large fit K cap
  have add: law fit p (fun σ s=>(statistic fit V σ s-A)^2)≤law fit p (fun σ s=>2*markError σ s+2*permError σ s):=by
    apply PermissionExponentialTail.monotone fit p (nonnegative e β bb)
    intro σ s;dsimp only [markError,permError]
    nlinarith only [sq_nonneg (statistic fit V σ s-2*M σ+A)]
  rw [PermissionExponentialTail.add,PermissionExponentialTail.scale,PermissionExponentialTail.scale] at add
  change law fit p (fun σ s=>(statistic fit V σ s-A)^2)≤_;linarith only [add,mark,perm]

include bb good large in
omit [Fintype E] [Fintype Q] in
theorem tail (r:ℝ)(rp:0<r):
    let p:=probability (k:=k) e β;let V:=output (k:=k) e v q
    law fit p (fun σ s=>PermissionExponentialTail.hit r (statistic fit V σ s-average fit p V))≤68*k/r^2:=by
  let p:=probability (k:=k) e β;let V:=output (k:=k) e v q;let Y:=fun σ s=>statistic fit V σ s-average fit p V
  have lt:law fit p (fun σ s=>r^2*PermissionExponentialTail.hit r (Y σ s))≤law fit p (fun σ s=>(Y σ s)^2):=by
    apply PermissionExponentialTail.monotone fit p (nonnegative e β bb)
    intro σ s;unfold PermissionExponentialTail.hit;split
    · rename_i h
      rw [mul_one];exact ((sq_le_sq₀ rp.le (abs_nonneg _)).mpr h).trans_eq (sq_abs _)
    · rw [mul_zero];exact sq_nonneg _
  rw [PermissionExponentialTail.scale] at lt
  apply (le_div_iff₀ (sq_pos_of_pos rp)).mpr
  rw [mul_comm]
  exact lt.trans (variance e β v bb good fit large q)

#print axioms variance
#print axioms tail
end Paper7.PermissionMenuChebyshev
