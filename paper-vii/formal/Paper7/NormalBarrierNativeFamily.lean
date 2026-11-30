import Paper7.NormalBarrierExposedLists

/-! Quantifier closure for actual reflected source charts: one graph
and one normalized distribution precede every later finite menu of
public allocations, working precisions, physical cuts and thresholds. -/

noncomputable section
namespace Paper7.NormalBarrier.ExposedSupport
open DNNF Crossing Records OwnerCut
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem native_family (m:ℕ) (hm:0<m) :
    ∃G:Graph (Fin (4*m)),(∀v,(G.adj v).card≤64) ∧
      ∃ν:((Fin (4*m)→Bool)→ℝ),(∑z,ν z)=1 ∧ (∀z,0≤ν z) ∧ (∀z,0<ν z→G.pos z) ∧
        ∀{J:Type} [Fintype J] {K A B D:J→ℕ} (C:∀j,Chart G (K j) (A j) (B j))
          (W:J→Type) [∀j,CommRing (W j)] (cuts:∀j,Node (C j) (W j) (D j)→Bool)
          (_reduce:∀j,W j→+*ZMod 2) (_coeff:∀j,TruncatedProbeMenu.Base→+*W j) (t:J→ℝ),
          (∀j,Balanced (4*m) (originals (chartGeometry (C j) (W j) (D j)) (cuts j)))→(∀j,0≤t j)→
          mass ν (fun z=>∃j,lowLists (C j) (W j) (D j) (cuts j) (t j) z)≤(∑j,t j)*Real.exp (-price*(4*m)) := by
  obtain ⟨G,deg,total,positive,support,law⟩:=family_menu m hm
  refine ⟨G,deg,positiveWeight G chance,total,positive,support,?_⟩
  intro J jf K A B D C W S cuts reduce coeff t bal nonneg
  have explicit : MenuBound G (positiveWeight G chance) (4*m) (price*(4*m)) := by
    intro K kf F T h e
    simpa only [neg_mul] using law F T h e
  let ν : (Fin (4*m)→Bool)→ℝ := @positiveWeight _ _ (instDecidableEqFin (4*m)) G chance
  let dc : DecidableEq (Fin (4*m)):=fun a b=>Classical.propDecidable (a=b)
  have converted : @MenuBound (Fin (4*m)) _ dc G ν (4*m) (price*(4*m)) := by
    have e : dc=instDecidableEqFin (4*m):=Subsingleton.elim _ _
    rw [e]; exact fun {J} [Fintype J]=>@explicit J _
  have result:=physical_menu C W cuts reduce coeff t ν positive (fun {K} [Fintype K]=>@converted K _) bal nonneg
  rw [←neg_mul] at result
  convert result using 1
  congr 1
  exact Subsingleton.elim _ _

end Paper7.NormalBarrier.ExposedSupport

#print axioms Paper7.NormalBarrier.ExposedSupport.native_family
