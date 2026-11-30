import Paper7.AlgebraPermissionMenuCubic

/-! At the cubic menu schedule the same physical retained count and all
signed margins follow using solely the direct variance and Chebyshev
bounds. -/
namespace Paper7.PermissionMenuChebyshevWitness
open Finset Equiv DrawLaw TourSampling MainAverage PairBias PermissionMarkedDraw
  PermissionPhysicalConcentration PermissionJointMoment PermissionMenuSchedule PermissionRetainedQuads
  PermissionRejectedPairs PermissionMenuCubic
open scoped Classical BigOperators

variable {N k:ℕ} {J E Q:Type} [Fintype J] [Nonempty J] [Fintype E] [Fintype Q]
  (e:Live N J≃E)(β:E→ℚ)(v:Q→E×E→Bool→ℚ)(bb:∀x,|β x|≤1)(good:∀q p o,|v q p o|≤1)
  (fit:6*k≤N)(large:8≤N)

include bb good large in
theorem common (r:Q→ℝ)(pos:∀q,0<r q)(room:(∑q,68*(k:ℝ)/(r q)^2)<1):
    ∃σ:Perm (Fin N),∃m:Fin k→PairRounding.Option J,∀q,
      |((∑i,draw e v q (DrawLaw.split (project (BlockSpread.actual fit i) σ)) (m i)):ℚ)-
        (k:ℝ)*(mean (orient β v q):ℚ)|<r q+8*k/N:=by
  let p:=probability (k:=k) e β
  let vals:=output (k:=k) e v
  let event(q:Q)(σ:Perm (Fin N))(m:Fin k→PairRounding.Option J):=PermissionExponentialTail.hit (r q)
    (statistic fit (vals q) σ m-average fit p (vals q))
  have found:∃σ:Perm (Fin N),∃m:Fin k→PairRounding.Option J,∀q,
      |statistic fit (vals q) σ m-average fit p (vals q)|<r q:=by
    by_contra! failure
    have all(σ:Perm (Fin N))(m:Fin k→PairRounding.Option J):1≤∑q,event q σ m:=by
      obtain ⟨q,yes⟩:=failure σ m
      have one:event q σ m=1:=if_pos yes
      rw [←one];apply single_le_sum _ (mem_univ q);intro i _
      dsimp only [event,PermissionExponentialTail.hit];split <;> norm_num
    have bad:=PermissionExponentialTail.monotone fit p (nonnegative e β bb) all
    rw [PermissionExponentialTail.constant fit p (normalized e β),PermissionExponentialTail.sum fit p event] at bad
    exact room.not_ge (bad.trans (sum_le_sum (fun q _=>PermissionMenuChebyshev.tail e β v bb good fit large q (r q) (pos q))))
  obtain ⟨σ,m,all⟩:=found
  refine ⟨σ,m,fun q=>?_⟩
  let W:=statistic fit (vals q) σ m
  let T:=average fit p (vals q)
  let A:ℝ:=k*(mean (orient β v q):ℚ)
  have actual:((∑i,draw e v q (DrawLaw.split (project (BlockSpread.actual fit i) σ)) (m i):ℚ):ℝ)=W:=by simp only [Rat.cast_sum];rfl
  rw [actual];change |W-A|<_
  exact (abs_sub_le W T A).trans_lt (add_lt_add_of_lt_of_le (all q) (estimate e β v fit bb good large q))

variable {L widthMax:ℕ}(S:Finset E)[Nonempty S](b:S→ℚ)(c:Q→E→Bool)(w:Q→ℕ)

theorem attained (lp:0<L)(qp:0<widthMax)(big:40≤N)(funds:10^25*cubeLoad L widthMax≤N)
    (total:Fintype.card Q≤L*widthMax)(sizes:∀i,0<w i ∧ w i≤widthMax)
    (mass:99*Fintype.card E≤100*S.card)(bound:∀x,|b x|≤1)
    (cov:∀i,3*CommonBias.scale (w i)/(1600*L)≤|mean (fun x:S=>b x*centered (fun y:S=>c i y.val) x)|):
    let fit:6*(N/20)≤N:=by omega
    ∃σ:Perm (Fin N),∃marks:Fin (N/20)→PairRounding.Option J,
      N/20≤2*(retained e S fit σ marks).card ∧ ∀i,
      (margin N L (w i):ℚ)≤|signed e S c fit σ marks i| ∧ N≤4000000000*L*margin N L (w i)*(w i).sqrt:=by
  let fit:6*(N/20)≤N:=by omega
  have geom:=ready_of_cubic lp qp funds
  have r2:=(room lp qp geom).1
  have count:Fintype.card (Option Q)≤L*widthMax+1:=by rw [Fintype.card_option];omega
  apply PermissionMenuRetained.from_observations e S b c w lp big r2 sizes mass cov
  exact common e (mask S b) (score S c) (bias_cap S b bound) (limit S c) fit (by omega)
    (fun _=>radius N L widthMax) (fun _=>lt_of_lt_of_le (by norm_num) r2)
    (PermissionMenuCubic.union (by omega) lp qp fit count funds)

#print axioms common
#print axioms attained
end Paper7.PermissionMenuChebyshevWitness
