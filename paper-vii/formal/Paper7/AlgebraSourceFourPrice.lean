import Paper7.AlgebraSourceFourRestriction
import Paper7.AlgebraDecisionFrontier

/-! The full original floor(N/4) restriction supplies the original
signed-product and equal-weight decision prices. The same CNF and actual
physical group owners remain fixed throughout. -/
namespace Paper7.SourceFourPrice
open HCSwitch HCPermissions OrdinaryPermissions CopyCuts MixedDraw AnalysisSplit SwitchRank SeparatedRank
open scoped Classical BigOperators
variable {Q T R K F:Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype T]
  [CommRing R] [Field K] [Field F] {N K₀:ℕ}

theorem frontier [Nonempty (Fin K₀)] (root:Fin N) (large:320≤N) (c:Q→Port N K₀→Bool)
    (lo:∀q,(Fintype.card (Edge N):ℚ)*K₀/10≤SourceSampling.population (fun q e j=>c q (e,j)) q)
    (hi:∀q,SourceSampling.population (fun q e j=>c q (e,j)) q≤9*Fintype.card (Edge N)*K₀/10)
    (copyRoom:100*Fintype.card Q≤N*(N-1))
    (sampling:330000*Fintype.card Q<N/4)
    (d:ℕ) (width:1000*d*Fintype.card Q≤N)
    (rounding:Fintype.card Q*(N/4)≤d^2)
    (φ:R→+*K) (ψ:R→+*F) (inj:Function.Injective φ) (two:(2:F)=0)
    (O:(Port N K₀→Bool)→R) (parity:∀x,ψ (O x)=(countCNF root x:F))
    (terms:T→Term c K) (sum:∀x,φ (O x)=∑t,work c (terms t) x) :
    2^d≤Fintype.card T := by
  let k:=N/4
  let fit:4*k≤N:=Nat.mul_div_le N 4
  obtain ⟨ρ,σ,pick,actual,cuts⟩:=SourceFourRestriction.copies root large c lo hi copyRoom sampling
  let C:=color (fun q e j=>c q (e,j)) ρ
  let S:=ring fit σ
  let X:=ArcFactors.owner S pick C false
  let Y:=ArcFactors.owner S pick C true
  have lower (q:Q):(2:ℚ)*d*Fintype.card Q≤crossings X Y q := by
    have hc:(N:ℚ)/500<crossings X Y q:=cuts q
    have wd:(1000:ℚ)*d*Fintype.card Q≤N:=by exact_mod_cast width
    linarith only [hc,wd]
  obtain ⟨δ,price⟩:=signed_price (R:=R) (K:=K) (F:=F) (T:=T) X Y d lower (by rw [Fintype.card_fin];exact_mod_cast rounding)
  let input:=fun x y:Fin k→Bool=>expand ρ (ArcFactors.input S pick δ x y)
  let W:Matrix (Fin k→Bool) (Fin k→Bool) R:=fun x y=>O (input x y)
  let H:=fun t=>ArcFactors.restrictTerm S pick C δ (compress c ρ (terms t))
  apply price φ ψ inj two W _ H (fun t=>(terms t).atCut) _ (fun _=>rfl) (fun _=>rfl)
  · intro x y
    apply (parity (input x y)).trans
    exact congrArg (fun m:ℕ=>(m:F)) (actual (signs δ x y))
  · ext x y
    change φ (O (input x y))=_
    rw [Matrix.sum_apply,sum]
    apply Finset.sum_congr rfl
    intro t _
    exact ((ArcFactors.restricted S pick C δ x y (compress c ρ (terms t))).trans (compressed c ρ _ _)).symm


#print axioms frontier
end Paper7.SourceFourPrice
