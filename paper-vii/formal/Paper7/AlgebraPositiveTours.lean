import Paper7.AlgebraTourConcentration
import Paper7.AlgebraCopyCuts

/-! The common positive input law is exactly the uniform law on
all real directed Hamiltonian cycles. The root CNF accepts each with
one model and the number of red arc permissions is concentrated for
all balanced cuts of that same law. -/

namespace Paper7.TourSampling
open MainAverage Finset RootedWalk HCSwitch HCPermissions OrdinaryPermissions MatchingPermutation HamiltonianWitness PermanentEncoding
open scoped Classical BigOperators
variable {n K:ℕ}
abbrev Cycle (n:ℕ):=RootedWalk.Cycles (n:=n)
abbrev Order (n:ℕ):=Equiv.Perm (Fin (n+1))

def sampled (σ:Order n) : Cycle n := ⟨successor σ,successor_spans σ⟩

noncomputable def cycles_chart (n:ℕ) : Order n ≃ Fin (n+1)×Cycle n where
  toFun σ:=(σ 0,sampled σ)
  invFun z:=((cycleEquiv z.1).symm z.2).val
  left_inv σ:=congrArg Subtype.val ((cycleEquiv (σ 0)).symm_apply_apply (⟨σ,rfl⟩:Orders (σ 0)))
  right_inv z:=Prod.ext ((cycleEquiv z.1).symm z.2).property ((cycleEquiv z.1).apply_symm_apply z.2)

theorem number_cycles (n:ℕ) : Fintype.card (Cycle n)=n.factorial := by
  have h:=Fintype.card_congr (cycles_chart n)
  rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Nat.factorial_succ] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h.symm

theorem uniform_cycles (f:Cycle n→ℚ) : mean (fun σ:Order n=>f (sampled σ))=mean f := by
  have m:(∑σ:Order n,f (sampled σ))=(n+1:ℕ)*∑T:Cycle n,f T := by
    change (∑σ:Order n,f ((cycles_chart n) σ).2)=_
    rw [(cycles_chart n).sum_comp (fun z=>f z.2),Fintype.sum_prod_type]
    simp
  unfold mean;rw [m,Fintype.card_perm,Fintype.card_fin,Nat.factorial_succ,number_cycles,Nat.cast_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast (Nat.succ_ne_zero n))

def available (c:Cycle n) (e:CopyCuts.Edge (n+1)) := decide (c.val e.val.1=e.val.2)
def colorWeight (C:MixedDraw.Arc (Fin (n+1))→Bool) (x:Arrow (Fin (n+1))) : ℚ :=
  (C (x false,x true)).toNat
def cycleRed (C:MixedDraw.Arc (Fin (n+1))→Bool) (c:Cycle n) : ℚ := ∑v,(C (v,c.val v)).toNat

set_option maxHeartbeats 1000000 in
theorem has_one (root:Fin (n+1)) (hn:2≤n+1) (rep:CopyCuts.Edge (n+1)→Fin K) (c:Cycle n) :
    Fintype.card (model (immutable (loopless (n+1)) root (bits (fun _=>true)
      (fun e j=>if j=rep e then available c e else true))))=1 := by
  rw [full_cube]
  let σ:=((cycleEquiv root).symm c).val
  have same:successor σ=c.val:=congrArg Subtype.val ((cycleEquiv root).apply_symm_apply c)
  let eq:=filtered (loopless (n+1)) (fun v w=>c.val v=w) (by
    intro v w h;subst w;apply decide_eq_true;rw [←same];exact (avoids_self hn σ v).symm)
  let T:= {f:Equiv.Perm (Fin (n+1)) // (∀v,c.val v=f v) ∧ f.IsCycleOn Set.univ}
  letI : Unique T:={default:=⟨c.val,fun _=>rfl,c.property⟩,uniq:=fun f=>Subtype.ext (Equiv.ext (fun v=>(f.property.1 v).symm))}
  apply (Fintype.card_congr (Equiv.subtypeEquivRight (fun z=>?_))).trans ((Fintype.card_congr eq).trans (Fintype.card_unique (α:=T)))
  simp only [available,decide_eq_true_eq]

theorem step_move (h:2≤n+1) (v:Fin (n+1)) : finRotate (n+1) v≠v := by
  simpa using avoids_self h (1:Equiv.Perm (Fin (n+1))) v

theorem real_red (h:2≤n+1) (C:MixedDraw.Arc (Fin (n+1))→Bool) (σ:Order n) :
    red (finRotate (n+1)) (step_move h) (colorWeight C) σ=cycleRed C (sampled σ) := by
  rw [cycleRed,←Equiv.sum_comp σ (fun v=>(C (v,(sampled σ).val v)).toNat:Fin (n+1)→ℚ)]
  apply sum_congr rfl;intro i _
  change ((C (σ i,σ (finRotate (n+1) i))).toNat:ℚ)=(C (σ i,successor σ (σ i))).toNat
  rw [successor_on]

theorem cut_mean (h:2≤n+1) (C:MixedDraw.Arc (Fin (n+1))→Bool) :
    mean (cycleRed C)=(n+1:ℕ)*mean (colorWeight C) := by
  rw [←uniform_cycles];simp_rw [←real_red h]
  simpa only [Fintype.card_fin] using red_mean (finRotate (n+1)) (step_move h) (colorWeight C)

theorem cycle_spread (h:8≤n+1) (C:MixedDraw.Arc (Fin (n+1))→Bool) :
    mean (fun c=>(cycleRed C c-(n+1:ℕ)*mean (colorWeight C))^2)≤19*(n+1:ℕ) := by
  rw [←uniform_cycles];simp_rw [←real_red (show 2≤n+1 by omega)]
  apply variance_bound _ _ _ _ _ h <;> intro e <;> unfold colorWeight <;> cases C (e false,e true) <;> norm_num

noncomputable def extreme (C:MixedDraw.Arc (Fin (n+1))→Bool) (c:Cycle n) :=
  indicator (cycleRed C c<(n+1:ℕ)/6 ∨ 5*(n+1:ℕ)/6<cycleRed C c)

theorem central (h:8≤n+1) (C:MixedDraw.Arc (Fin (n+1))→Bool)
    (lo:(1:ℚ)/3≤mean (colorWeight C)) (hi:mean (colorWeight C)≤2/3) :
    mean (extreme C)≤684/(n+1:ℕ) := by
  let N:ℚ:=((n+1:ℕ):ℚ)
  let p:=mean (colorWeight C)
  have pos:0<N:=by dsimp [N];positivity
  have low:N/3≤N*p:=by nlinarith only [mul_le_mul_of_nonneg_left lo pos.le]
  have high:N*p≤2*N/3:=by nlinarith only [mul_le_mul_of_nonneg_left hi pos.le]
  have each (c:Cycle n) : (N/6)^2*extreme C c≤(cycleRed C c-N*p)^2 := by
    unfold extreme indicator
    change (N/6)^2*(if cycleRed C c<N/6 ∨ 5*N/6<cycleRed C c then 1 else 0)≤_
    split
    · next bad=>
        rw [mul_one]
        rcases bad with ml|mh
        · have val: N/6≤-(cycleRed C c-N*p):=by linarith
          simpa only [neg_sq] using (sq_le_sq₀ (by positivity) (by linarith :0≤-(cycleRed C c-N*p))).mpr val
        · exact (sq_le_sq₀ (by positivity) (by linarith :0≤cycleRed C c-N*p)).mpr (by linarith)
    · rw [mul_zero];exact sq_nonneg _
  have sum:=(mean_mono each).trans (cycle_spread h C)
  have left:mean (fun c=>(N/6)^2*extreme C c)=(N/6)^2*mean (extreme C):=by unfold mean;rw [←mul_sum];ring
  rw [left] at sum
  change (N/6)^2*mean (extreme C)≤19*N at sum
  change mean (extreme C)≤684/N
  apply (le_div_iff₀ pos).mpr
  exact le_of_mul_le_mul_left (a:=N) (by nlinarith only [sum]) pos

#print axioms cycles_chart
#print axioms number_cycles
#print axioms uniform_cycles
#print axioms has_one
#print axioms cycle_spread
#print axioms central
end Paper7.TourSampling
