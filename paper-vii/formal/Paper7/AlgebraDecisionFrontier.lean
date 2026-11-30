import Paper7.AlgebraDecisionMinor
import Paper7.AlgebraGroupTerms

/-! The physical common restriction contains a genuine 0--1 ordinary
model count on the equal-weight slice. Correctness need only hold
there for the decision entrance lower bound. -/

namespace Paper7.CopyCuts
open Finset HCSwitch MixedDraw SwitchRank AnalysisSplit SeparatedRank DecisionMinor
open scoped Classical BigOperators
variable {Q T R K F:Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype T]
  [CommRing R] [Field K] [Field F] {N K₀:ℕ}

theorem decision_frontier [Nonempty (Fin K₀)] (root:Fin N) (c:Q→Port N K₀→Bool)
    (lo:∀q,(Fintype.card (Edge N):ℚ)*K₀/10≤SourceSampling.population (fun q e j=>c q (e,j)) q)
    (hi:∀q,SourceSampling.population (fun q e j=>c q (e,j)) q≤9*Fintype.card (Edge N)*K₀/10)
    (copyRoom:100*Fintype.card Q≤N*(N-1)) (k d:ℕ) (blocks:1000*(4*k+2)≤N)
    (width:2*d*Fintype.card Q+Nat.clog 2 (Fintype.card Q)≤k/16384) (rounding:Fintype.card Q*k≤d^2)
    (φ:R→+*K) (ψ:R→+*F) (inj:Function.Injective φ)
    (O:(Port N K₀→Bool)→R) (promise:∀x,countCNF root x≤1→ψ (O x)=(countCNF root x:F))
    (terms:T→Term c K) (sum:∀x,φ (O x)=∑t,work c (terms t) x):
    2^d≤(k+1)*Fintype.card T:=by
  letI:Nonempty (Fin N):=⟨root⟩
  obtain ⟨ρ,bal⟩:=balanced (fun q e j=>c q (e,j)) lo hi copyRoom
  let C:=color (fun q e j=>c q (e,j)) ρ
  obtain ⟨fit,σ,pick,actual,cuts⟩:=common_source root (by omega) ρ C k bal blocks
  let S:=ring fit σ
  let X:=ArcFactors.owner S pick C false
  let Y:=ArcFactors.owner S pick C true
  have lower(q:Q):(2:ℚ)*d*Fintype.card Q≤crossings X Y q:=by
    have hc:k/16384≤crossings X Y q+Nat.clog 2 (Fintype.card Q):=cuts q
    exact_mod_cast (show 2*d*Fintype.card Q≤crossings X Y q by omega)
  obtain ⟨δ,good⟩:=margin X Y d lower (by rw [Fintype.card_fin];exact_mod_cast rounding)
  let inp:=fun x y:Fin k→Bool=>expand ρ (ArcFactors.input S pick δ x y)
  let W:Matrix (Fin k→Bool) (Fin k→Bool) R:=fun x y=>O (inp x y)
  let H:=fun t=>ArcFactors.restrictTerm S pick C δ (compress c ρ (terms t))
  have ordinary(x y:Fin k→Bool):countCNF root (inp x y)=number δ x y:=actual (signs δ x y)
  have hsum:φ.mapMatrix W=∑t,(H t).matrix:=by
    ext x y;change φ (O (inp x y))=_
    rw [Matrix.sum_apply,sum];apply sum_congr rfl;intro t _
    exact ((ArcFactors.restricted S pick C δ x y (compress c ρ (terms t))).trans (compressed c ρ _ _)).symm
  have hp(x y:Slice (Fin k) (k/2)):ψ (W (DecisionMinor.bits x) (DecisionMinor.bits y))=(number δ (DecisionMinor.bits x) (DecisionMinor.bits y):F):=by
    change ψ (O (inp (DecisionMinor.bits x) (DecisionMinor.bits y)))=_
    rw [promise,ordinary];rw [ordinary,identity];split <;> omega
  have pr:=DecisionMinor.price φ ψ inj δ (k/2) W H hp hsum
  rw [Fintype.card_fin] at pr
  have gap (t:T):d≤(H t).imbalance:=deficit X Y δ ((terms t).atCut) d (good _) (H t) rfl rfl
  have upper:(∑t,2^(k-(H t).imbalance))≤Fintype.card T*2^(k-d):=by
    calc
      _≤∑_t:T,2^(k-d):=sum_le_sum (fun t _=>Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (gap t) _))
      _=_:=by simp
  have Qpos:0<Fintype.card Q:=Fintype.card_pos
  have kd:d≤k:=by
    have a:d≤d*Fintype.card Q:=Nat.le_mul_of_pos_right d Qpos
    have hh:k/16384≤k:=Nat.div_le_self ..;nlinarith only [a,hh,width]
  exact DecisionMinor.uniform k d _ kd (pr.trans upper)

#print axioms decision_frontier
end Paper7.CopyCuts
