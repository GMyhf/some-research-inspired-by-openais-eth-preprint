import Paper7.AlgebraSharpConcentration

/-! Identification with the original red adjacency count, followed by
Chebyshev with the printed 108/N tail on the common positive law. -/

namespace Paper7.TourMarginals
open Equiv Equiv.Perm Finset CycleCompletion MainAverage TourSampling
open scoped Classical BigOperators
variable {N:ℕ}
abbrev W (N:ℕ):=Fin (N+3)
def redSet (C:W N×W N→Bool) := univ.filter (fun e:Arc (W N)=>C e.val=true)

theorem red_load (C:W N×W N→Bool) (f:Spanning (W N)) :
    load (redSet C) f=cycleRed (n:=N+2) C f := by
  classical
  have ne(v:W N):v≠f.val v:=(f.property.apply_ne Set.nontrivial_univ (Set.mem_univ v)).symm
  let eq:{e:↥(redSet C) // hit f e.val} ≃ {v:W N // C (v,f.val v)=true}:=
    {toFun:=fun e=>⟨e.val.val.val.1,by
       have h:C e.val.val.val=true:=(mem_filter.mp e.val.property).2
       change C (e.val.val.val.1,f.val e.val.val.val.1)=true
       rw [show f.val e.val.val.val.1=e.val.val.val.2 from e.property];exact h⟩
     invFun:=fun v=>⟨⟨⟨(v.val,f.val v.val),ne v.val⟩,mem_filter.mpr ⟨mem_univ _,v.property⟩⟩,rfl⟩
     left_inv:=fun e=>by apply Subtype.ext;apply Subtype.ext;apply Subtype.ext;exact Prod.ext rfl e.property
     right_inv:=fun _=>rfl}
  unfold load bit;rw [sum_indicator_card,Fintype.card_congr eq]
  unfold cycleRed
  rw [←sum_indicator_card (fun v:W N=>C (v,f.val v)=true)]
  apply sum_congr rfl;intro v _;cases h:C (v,f.val v) <;> simp [indicator]

theorem exact_cut_mean (C:W N×W N→Bool) : mean (cycleRed (n:=N+2) C)=(redSet C).card/(N+2:ℕ) := by
  have eq:load (redSet C)=cycleRed (n:=N+2) C:=funext (red_load C)
  rw [←eq];exact load_mean (Fintype.card_fin _) _

theorem cut_variance (C:W N×W N→Bool) (four:4≤N+3) :
    mean (fun f:TourSampling.Cycle (N+2)=>(cycleRed C f-(redSet C).card/(N+2:ℕ))^2)≤3*(N+3:ℕ) := by
  simp_rw [←red_load];exact threeN (Fintype.card_fin _) _ four

theorem sharp_tail (C:W N×W N→Bool) (four:4≤N+3)
    (lo:(N+3:ℕ)/3≤((redSet C).card:ℚ)/(N+2:ℕ))
    (hi:((redSet C).card:ℚ)/(N+2:ℕ)≤2*(N+3:ℕ)/3) :
    mean (extreme (n:=N+2) C)≤108/(N+3:ℕ) := by
  let V:ℚ:=(N+3:ℕ)
  let μ:ℚ:=(redSet C).card/(N+2:ℕ)
  have pos:0<V:=by dsimp [V];positivity
  have low:V/3≤μ:=lo
  have high:μ≤2*V/3:=hi
  have each (c:TourSampling.Cycle (N+2)):(V/6)^2*extreme C c≤(cycleRed C c-μ)^2:=by
    unfold extreme indicator
    change (V/6)^2*(if cycleRed C c<V/6 ∨ 5*V/6<cycleRed C c then 1 else 0)≤_
    split
    · next bad=>
      rw [mul_one]
      rcases bad with l|h
      · have z:V/6≤-(cycleRed C c-μ):=by linarith
        simpa only [neg_sq] using (sq_le_sq₀ (by positivity) (by linarith:0≤-(cycleRed C c-μ))).mpr z
      · exact (sq_le_sq₀ (by positivity) (by linarith:0≤cycleRed C c-μ)).mpr (by linarith)
    · rw [mul_zero];exact sq_nonneg _
  have sum:=(mean_mono each).trans (cut_variance C four)
  rw [AnalysisSplit.mean_scale] at sum
  change (V/6)^2*mean (extreme C)≤3*V at sum
  change mean (extreme C)≤108/V
  apply (le_div_iff₀ pos).mpr
  exact le_of_mul_le_mul_left (a:=V) (by nlinarith only [sum]) pos

#print axioms red_load
#print axioms exact_cut_mean
#print axioms cut_variance
#print axioms sharp_tail
end Paper7.TourMarginals
