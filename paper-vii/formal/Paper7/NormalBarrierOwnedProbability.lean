import Paper7.NormalBarrierOwnedLocals
import Paper7.NormalBarrierSamplingConditional

/-! The exact original fingerprint guarantee for privately owned bits.
The bounded real sampler is measured in its whole fair-tape space,
including the tapes on which it reports failure. -/
noncomputable section
namespace Paper7.NormalBarrier.OwnedLocals
open scoped BigOperators Classical
variable {E S K : Type*} [Fintype E] [Fintype S] [DecidableEq S]
  [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {w : ℕ}

def bad (H : Model E S w) (grid : Finset K) :=
  (Fintype.piFinset (fun _ : Fin w=>grid)).filter (fun z=>contract H z=0)

omit [Fintype K] in
theorem failure_rate (H : Model E S w) (W : Finset (Finset (Fin w))) (yes : W.Nonempty)
    (odd : ∀A∈W,Odd (extensions H A).card) (reject : ∀A∉W,(extensions H A).card=0)
    (grid : Finset K) :
    ((bad H grid).card:ℚ≥0)/(grid.card:ℚ≥0)^w≤(w:ℚ≥0)/grid.card := by
  have h:=MvPolynomial.schwartz_zippel_totalDegree (Fingerprint.poly_nz (K:=K) W yes) grid
  have d:=Fingerprint.poly_degree (K:=K) W
  unfold bad
  simp_rw [fingerprint H W odd reject]
  exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast d) (by positivity))

omit [Fintype K] [DecidableEq K] in
theorem no_false_hit (H : Model E S w) (empty : ∀A,(extensions H A).card=0) (z : Fin w→K) :
    contract H z=0 := by
  rw [fingerprint H ∅ (by simp) (fun A _=>empty A),Fingerprint.polynomial,Finset.sum_empty,map_zero]

omit [Fintype K] [DecidableEq K] in
theorem single_good (H : Model E S w) (A : Finset (Fin w)) (one : Odd (extensions H A).card)
    (reject : ∀B,B≠A→(extensions H B).card=0) (z : Fin w→K) (nz : ∀i,z i≠0) :
    contract H z≠0 := by
  rw [fingerprint H {A} (by simpa using one) (by simpa using reject),Fingerprint.polynomial,
    Finset.sum_singleton,map_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>by simpa using nz i)

def nonzeroGrid : Finset K := Finset.univ.erase 0
def hit (H : Model E S w) (z : Sampling.Outcome (K:=K) w) : Bool := decide (contract H z.val≠0)

omit [Fintype E] [Fintype S] [DecidableEq S] [CharP K 2] in
theorem outcome_card : Fintype.card (Sampling.Outcome (K:=K) w)=(nonzeroGrid (K:=K)).card^w := by
  rw [Fintype.card_subtype]
  have eq:(Finset.univ.filter (fun z : Fin w→K=>∀i,z i≠0))=
      Fintype.piFinset (fun _ : Fin w=>nonzeroGrid (K:=K)) := by
    ext z;simp [nonzeroGrid]
  rw [eq,Fintype.card_piFinset_const]

omit [CharP K 2] in
theorem miss_count (H : Model E S w) :
    (Finset.univ.filter (fun z : Sampling.Outcome (K:=K) w=>contract H z.val=0)).card=
      (bad H (nonzeroGrid (K:=K))).card := by
  apply Finset.card_bij (fun z _=>z.val)
  · intro z hz
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hz
    simp [bad,nonzeroGrid,z.property,hz]
  · intro a _ b _ eq;exact Subtype.ext eq
  · intro z hz
    have grid:∀i,z i≠0 := by
      simpa [nonzeroGrid] using (Finset.mem_filter.mp hz).1
    exact ⟨⟨z,grid⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩,rfl⟩

theorem half (H : Model E S w) (W : Finset (Finset (Fin w))) (yes : W.Nonempty)
    (odd : ∀A∈W,Odd (extensions H A).card) (reject : ∀A∉W,(extensions H A).card=0)
    (size : 2*w+1≤Fintype.card K) :
    Fintype.card (Sampling.Outcome (K:=K) w)≤2*Sampling.count (hit (K:=K) H) := by
  let grid:=nonzeroGrid (K:=K)
  have gc:grid.card=Fintype.card K-1:=by simp [grid,nonzeroGrid]
  have pos:0<grid.card:=by rw [gc];have two:=Fintype.one_lt_card (α:=K);omega
  have bound:2*w≤grid.card:=by rw [gc];omega
  have rate:=failure_rate H W yes odd reject grid
  have halfRate:((bad H grid).card:ℚ≥0)/(grid.card:ℚ≥0)^w≤1/2 := by
    apply rate.trans
    rw [div_le_div_iff₀ (by exact_mod_cast pos : 0<(grid.card:ℚ≥0)) (by norm_num)]
    simpa [mul_comm] using (show (2:ℚ≥0)*w≤grid.card by exact_mod_cast bound)
  rw [div_le_div_iff₀ (pow_pos (by exact_mod_cast pos) _) (by norm_num)] at halfRate
  have lose:2*(bad H grid).card≤grid.card^w:=by
    exact_mod_cast (by simpa [mul_comm] using halfRate : (2:ℚ≥0)*(bad H grid).card≤(grid.card:ℚ≥0)^w)
  have part:=Finset.filter_card_add_filter_neg_card_eq_card
    (s:=(Finset.univ:Finset (Sampling.Outcome (K:=K) w))) (fun z=>contract H z.val=0)
  simp only [Finset.card_univ,miss_count] at part
  have hc:Sampling.count (hit (K:=K) H)=
      (Finset.univ.filter (fun z : Sampling.Outcome (K:=K) w=>¬contract H z.val=0)).card := by
    simp [Sampling.count,hit]
  rw [←hc] at part
  change (bad H grid).card+Sampling.count (hit (K:=K) H)=Fintype.card (Sampling.Outcome (K:=K) w) at part
  have total:=outcome_card (K:=K) (w:=w)
  change _=grid.card^w at total
  omega

theorem sampled_three (H : Model E S w) (W : Finset (Finset (Fin w))) (yes : W.Nonempty)
    (odd : ∀A∈W,Odd (extensions H A).card) (reject : ∀A∉W,(extensions H A).card=0)
    (size : 2*w+1≤Fintype.card K) :
    let miss:=Finset.univ.filter
      (fun x : Sampling.Seed (K:=K) w (Sampling.drawBudget w)=>Sampling.trial (hit H) x=false)
    2*(Fintype.piFinset (fun _ : Fin 3=>miss)).card<
      Fintype.card (Fin 3→Sampling.Seed (K:=K) w (Sampling.drawBudget w)) :=
  Sampling.three w (hit H) (half H W yes odd reject size)

omit [Fintype K] in
theorem sampled_one_sided (H : Model E S w) (empty : ∀A,(extensions H A).card=0)
    (r : ℕ) (x : Sampling.Seed (K:=K) w r) : Sampling.trial (hit H) x=false := by
  unfold Sampling.trial
  split
  · simp [hit,no_false_hit H empty]
  · rfl

end Paper7.NormalBarrier.OwnedLocals
#print axioms Paper7.NormalBarrier.OwnedLocals.sampled_three
#print axioms Paper7.NormalBarrier.OwnedLocals.sampled_one_sided
