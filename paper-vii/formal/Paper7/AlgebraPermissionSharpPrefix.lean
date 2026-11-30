import Paper7.AlgebraPermissionMenuChebyshevWitness
import Paper7.AlgebraSourceFourSpread

/-! The disjoint permission sample on the first `4k` entries of the public
uniform permutation has the same entire marked law as its six-slot layout,
for every statistic on all the sampled endpoints and physical copy marks. -/
noncomputable section
namespace Paper7.PermissionSharpPrefix
open Equiv Function DrawLaw TourSampling PermissionExponentialMean PermissionMarkMoment
  PermissionJointMoment PermissionPhysicalConcentration
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
variable {N k:ℕ}

private def packed (h:4*k≤N):(Fin k×End4)↪Fin N :=
  ⟨fun z=>SourceFourSpread.actual h z.1 z.2,by
    intro a b eq
    have pair:=HCSwitch.index_injective h eq
    exact Prod.ext (congrArg (fun t:Fin k×Fin 4=>t.1) pair) (SourceFourSpread.slot_inj (congrArg (fun t:Fin k×Fin 4=>t.2) pair))⟩

private def spaced (h:6*k≤N):(Fin k×End4)↪Fin N :=
  ⟨fun z=>BlockSpread.actual h z.1 z.2,by
    intro a b eq
    have pair:=SixSwitch.index_inj h eq
    exact Prod.ext (congrArg (fun t:Fin k×Fin 6=>t.1) pair) (BlockSpread.slot_inj (congrArg (fun t:Fin k×Fin 6=>t.2) pair))⟩

private def seat (h:6*k≤N) : Perm (Fin N):=
  SourceSeats.complete (Equiv.refl _) (spaced h) (packed (by omega))

private def couple (h:6*k≤N) : Perm (Fin N)≃Perm (Fin N) where
  toFun σ:=(seat h).trans σ
  invFun σ:=(seat h).symm.trans σ
  left_inv σ:=Equiv.ext (fun x=>congrArg σ ((seat h).apply_symm_apply x))
  right_inv σ:=Equiv.ext (fun x=>congrArg σ ((seat h).symm_apply_apply x))

def endpoints (h:4*k≤N) (σ:Perm (Fin N)) (i:Fin k):End4↪Fin N:=project (SourceFourSpread.actual h i) σ

theorem slots (h:6*k≤N) (σ:Perm (Fin N)) (i:Fin k):
    project (BlockSpread.actual h i) (couple h σ)=endpoints (by omega) σ i:=by
  apply Embedding.ext
  intro x
  change σ (seat h (spaced h (i,x)))=σ (packed (by omega) (i,x))
  exact congrArg σ (SourceSeats.prescribed _ _ _ _)

variable {O:Type} [Fintype O] (p:Fin k→(End4↪Fin N)→O→ℝ)

noncomputable def law (h:4*k≤N) (Y:(Fin k→(End4↪Fin N))→(Fin k→O)→ℝ):ℝ:=
  avg (fun σ=>expect (weight (fun i=>p i (endpoints h σ i))) (Y (endpoints h σ)))

theorem joint (h:6*k≤N) (Y:(Fin k→(End4↪Fin N))→(Fin k→O)→ℝ):
    law p (by omega) Y=PermissionJointMoment.law h p
      (fun σ=>Y (fun i=>project (BlockSpread.actual h i) σ)):=by
  let f (σ:Perm (Fin N)):=expect (weight (local_ h p σ)) (Y (fun i=>project (BlockSpread.actual h i) σ))
  trans avg (f ∘ couple h)
  · unfold law
    congr 1
    funext σ
    change expect (weight (fun i=>p i (endpoints _ σ i))) (Y (endpoints _ σ))=
      expect (weight (fun i=>p i (project (BlockSpread.actual h i) (couple h σ))))
        (Y (fun i=>project (BlockSpread.actual h i) (couple h σ)))
    simp_rw [slots]
  · exact PermissionExponentialMean.equiv (couple h) f

variable {J E Q:Type} [Fintype J] [Nonempty J] [Fintype E] [Fintype Q]
    (e:PairBias.Live N J≃E)(β:E→ℚ)(v:Q→E×E→Bool→ℚ)

def total (q:Q) (a:Fin k→(End4↪Fin N)) (m:Fin k→PairRounding.Option J):ℝ:=
  ∑i,output e v q i (a i) (m i)

omit [Fintype E] [Fintype Q] in
/-- The variance in the literal first-`4k` experiment, with independent
uniform physical copies and the conditional orientation coin in every block. -/
theorem variance (h:6*k≤N) (large:8≤N) (bb:∀x,|β x|≤1) (good:∀q u o,|v q u o|≤1) (q:Q):
    let P:=probability (k:=k) e β
    let M:=law P (by omega) (total e v q)
    law P (by omega) (fun a m=>(total e v q a m-M)^2)≤68*k:=by
  dsimp only
  have mean_:law (probability (k:=k) e β) (by omega) (total e v q)=
      average h (probability e β) (output e v q):=by
    rw [joint _ h]
    apply mean_eq h (probability e β) (output e v q)
    exact normalized e β
  rw [mean_,joint _ h]
  exact PermissionMenuChebyshev.variance e β v bb good h large q

end Paper7.PermissionSharpPrefix
#print axioms Paper7.PermissionSharpPrefix.joint
#print axioms Paper7.PermissionSharpPrefix.variance
