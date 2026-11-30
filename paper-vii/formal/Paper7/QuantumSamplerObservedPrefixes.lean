import Paper7.QuantumSamplerTruncatedCharges

/-! The first N real fair bits determine the complete N-tick cost.
Longer deterministically padded streams cannot change the truncated
halting time or the largest work-head excursion already seen. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumFairPhysical QuantumOneWay
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl.Exchange.Controller
open scoped Classical
theorem cost_congr (b:Bool) (D:Decider) (o:Fin D.k) (u v:ℕ→Bool) (z:CircuitInput) (N:ℕ)
    (agree:∀j<N,u j=v j): observable b D o u z N=observable b D o v z N:=by
  have same (j:ℕ) (hj:j≤N):trace (fair D o) u (originalState D o z) j=trace (fair D o) v (originalState D o z) j:=by
    apply same_trace;intro i hi;apply agree i
    change i<0+j at hi;omega
  cases b with
  | true=>
    let p:=fun (w:ℕ→Bool) (t:ℕ)=>t≤N ∧ HaltsAt D o (trace (fair D o) w (originalState D o z) t)
    have eq:p u=p v:=by
      funext t;apply propext;dsimp only [p];by_cases ht:t≤N
      · rw [same t ht]
      · simp [ht]
    change spentTime D o u z N=spentTime D o v z N
    unfold spentTime;by_cases has:∃j,p u j
    · have other:∃j,p v j:=eq ▸ has
      rw [dif_pos has,dif_pos other]
      apply Nat.le_antisymm
      · apply Nat.find_min';exact (congrFun eq _).mpr (Nat.find_spec other)
      · apply Nat.find_min';exact (congrFun eq _).mp (Nat.find_spec has)
    · have other:¬∃j,p v j:=eq ▸ has
      rw [dif_neg has,dif_neg other]
  | false=>
    unfold observable;rw [if_neg (by decide : ¬(false=true))]
    unfold spentSpace
    congr 1;funext t;rw [same t.val (by omega)]
theorem marginal_projection (b:Bool) (D:Decider) (o:Fin D.k) (z:CircuitInput) (N:ℕ) (w:List Bool):
    costSample b D o z N (w.take N)=costSample b D o z N w:=by
  unfold costSample
  rw [cost_congr b D o (completion (w.take N)) (completion w) z N]
  intro j hj;simp [completion,List.getElem?_take_of_lt hj]
theorem observed_average (b:Bool) (D:Decider) (o:Fin D.k) (z:CircuitInput) (N:ℕ):
    avg (horizon z N) (costSample b D o z N)=avg N (costSample b D o z N):=by
  let m:=horizon z N
  have big:N≤m:=(Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega:0<z.n+1))
  have len:N+(m-N)=m:=by omega
  have projected:=avg_before N (m-N) (costSample b D o z N)
  rw [len] at projected;simp only [marginal_projection] at projected;exact projected
#print axioms observed_average
end Paper7.QuantumSamplingBranch
end
