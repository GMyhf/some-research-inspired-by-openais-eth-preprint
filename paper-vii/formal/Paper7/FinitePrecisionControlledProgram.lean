import Paper7.FinitePrecisionControlledBasis

/-! Backward effective precision for the actual typed bounded-control
program. Shared and wider physical registers are never promoted. -/

namespace Paper7.CorrelatedDegree

open MvPolynomial TruncatedProbeMenu NativeCauchy PromisePrecision FinitePrecision

variable {I S : Type} [Fintype I] [Fintype S]

theorem controlled_cells {raw : I→S→ℤ} {c L w f} (hf : Controlled raw c L w f)
    (P : ℕ) {k : ℕ} (hk : k≤w) (budget : max k c+L.sum≤P) :
    Cellwise (stageRaw (fun i s=>(raw i s : Base)) P c L) c k (fun s=>narrow hk (f s)) := by
  induction hf generalizing k with
  | input w i=>
    simpa only [stageRaw,map_intCast] using
      (Cellwise.input (raw:=fun i s=>(raw i s : Base)) (c:=c) k i)
  | constant L w z=>
    simpa only [map_intCast] using
      (Cellwise.constant (raw:=stageRaw (fun i s=>(raw i s : Base)) P c L) (c:=c) k (z:Base))
  | add _ _ ih jh=>simpa only [map_add] using (ih hk budget).add (jh hk budget)
  | sub _ _ ih jh=>simpa only [map_sub] using (ih hk budget).sub (jh hk budget)
  | mul _ _ ih jh=>simpa only [map_mul] using (ih hk budget).mul (jh hk budget)
  | reciprocal _ legal ih=>
    apply (ih hk budget).reciprocal
    intro s
    rw [←map_mul,legal,map_one]
  | project hw _ ih=>simpa only [narrow_trans] using ih (hk.trans hw) budget
  | @«section» L w h f _hw hc _ ih=>
    have hs := ih le_rfl (show max h c+L.sum≤P by omega)
    simp only [narrow_self] at hs
    simpa only [map_natCast] using (hs.section (w:=k) hc)
  | @select L w h f hc _ g _ ih jh=>
    have hs := ih le_rfl (show max h c+L.sum≤P by omega)
    simp only [narrow_self] at hs
    exact hs.select hc (fun b s=>narrow hk (g b s)) (fun b=>jh b hk budget)
  | @keep L w f a _ ih=>
    simp only [List.sum_cons] at budget
    have hs := ih hk (show max k c+L.sum≤P by omega)
    obtain ⟨u,hu,eu⟩ := stage_degree (fun i s=>(raw i s : Base)) P c L k (by omega) hs
    exact lattice_cellwise _ _ c k hu eu
  | @quotient L w a b f hb _ legal ih=>
    simp only [List.sum_cons] at budget
    have hs := ih (Nat.add_le_add_left hk b) (show max (b+k) c+L.sum≤P by omega)
    obtain ⟨u,hu,eu⟩ := stage_degree (fun i s=>(raw i s : Base)) P c L (b+k) (by omega) hs
    have leg (s:S) : (2:Base)^b∣u s := by
      apply (word_divisible_iff k b (u s)).mp
      rw [eu,EffectivePrecision.narrow_val,ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (pow_dvd_pow 2 (Nat.le_add_right b k))).mpr (legal s)
    obtain ⟨v,hv,ev⟩ := integral_divide (fun i s=>(raw i s : Base)) _ b hu leg
    apply lattice_cellwise _ _ c k hv
    intro s
    rw [←(scaled_word k b (v s)).2,←ev,eu]
    exact (EffectivePrecision.narrow_shift hk b (f s)).symm

theorem controlled_polynomial (raw : I→S→ℤ) (c : ℕ) (L : List ℕ) (p : ℕ)
    (f : S→Word p) (hf : Controlled raw c L p f) :
    ∃v : S→Base,∃Q : MvPolynomial I ℚ,
      Q.totalDegree ≤ controlledDegree (Fintype.card I) (max (max p c) 1+L.sum) c L.length ∧
      (∀s,eval (fun i=>(raw i s : ℚ)) Q=rationalMap (v s)) ∧
      (∀s,reduce p (v s)=f s) := by
  let P:=max (max p c) 1+L.sum
  have hs := controlled_cells hf P le_rfl (by dsimp [P];omega)
  simp only [narrow_self] at hs
  obtain ⟨v,hv,ev⟩ := stage_degree (fun i s=>(raw i s : Base)) P c L p (by dsimp [P];omega) hs
  obtain ⟨Q,hQ,eQ⟩ := (integral_mem _ _ v).mp hv
  refine ⟨v,Q,hQ,?_,ev⟩
  intro s
  simpa only [map_intCast] using eQ s

#print axioms controlled_cells
#print axioms controlled_polynomial

end Paper7.CorrelatedDegree
