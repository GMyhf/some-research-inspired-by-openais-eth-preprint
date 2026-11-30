import Paper7.AlgebraTreeElimination

/-! The counted elimination produces a genuine basis of the original fractional
column lattice. Coefficients are represented by their exact images in the field. -/

namespace Paper7.TreeDescent.Elimination

open scoped BigOperators

variable {O K : Type*} [CommRing O] [Field K] [Algebra O K]

structure Sound (O : Type*) [CommRing O] [Algebra O K] {w m : ℕ}
    (v : Fin m → Fin w → K) (g : Frame K w m) : Prop where
  width : g.rank ≤ w
  member : ∀ j, g.vector j ∈ Submodule.span O (Set.range v)
  integral : ∀ i j, ∃ c : O, algebraMap O K c = g.coeff i j
  recover : ∀ i k, v i k = ∑ j, g.coeff i j * g.vector j k
  independent : ∀ x : Fin g.rank → K, (∀ k, ∑ j, x j * g.vector j k = 0) → ∀ j, x j = 0

private def liftZero (O K : Type*) [CommRing O] [Field K] [Algebra O K] (w : ℕ) :
    (Fin w → K) →ₗ[O] (Fin (w+1) → K) where
  toFun x := Fin.cons 0 x
  map_add' _ _ := by funext k; cases k using Fin.cases <;> simp
  map_smul' _ _ := by funext k; cases k using Fin.cases <;> simp

private theorem lift_member {w m : ℕ} {t : Fin m → Fin w → K} {x : Fin w → K}
    {S : Submodule O (Fin (w+1) → K)} (h : ∀ i, liftZero O K w (t i) ∈ S)
    (hx : x ∈ Submodule.span O (Set.range t)) : liftZero O K w x ∈ S := by
  have sub : Submodule.span O (Set.range t) ≤ S.comap (liftZero O K w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  exact sub hx

private theorem skip_sound {w m : ℕ} (v : Fin m → Fin (w+1) → K)
    (hz : ∀ i, v i 0 = 0) (g : Frame K w m)
    (hg : Sound O (fun i k => v i k.succ) g) : Sound O v g.skip := by
  refine ⟨hg.width.trans (Nat.le_succ _), ?_, hg.integral, ?_, ?_⟩
  · intro j
    apply lift_member (t := fun i k => v i k.succ) _ (hg.member j)
    intro i
    have e : liftZero O K w (fun k => v i k.succ) = v i := by
      funext k
      cases k using Fin.cases with
      | zero => exact (hz i).symm
      | succ => rfl
    rw [e]
    exact Submodule.subset_span (Set.mem_range_self i)
  · intro i k
    cases k using Fin.cases with
    | zero => simp [Frame.skip,hz]
    | succ k => exact hg.recover i k
  · intro x hx j
    exact hg.independent x (fun k => hx k.succ) j

private theorem pivot_sound {w m : ℕ} (v : Fin m → Fin (w+1) → K) (p : Fin m)
    (hp : v p 0 ≠ 0) (hq : ∀ i, ∃ c : O, algebraMap O K c = v i 0 / v p 0)
    (g : Frame K w m)
    (hg : Sound O ((cleared v p (ratios v p).value).value) g) :
    Sound O v (g.addPivot (v p) (ratios v p).value) := by
  let q := (ratios v p).value
  let t := (cleared v p q).value
  let S := Submodule.span O (Set.range v)
  have hv (i : Fin m) : v i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have ht (i : Fin m) : liftZero O K w (t i) ∈ S := by
    obtain ⟨c,hc⟩ := hq i
    have e : liftZero O K w (t i) = v i - c • v p := by
      funext k
      cases k using Fin.cases with
      | zero =>
        change 0 = v i 0 - c • v p 0
        rw [Algebra.smul_def,hc,div_mul_cancel₀ _ hp,sub_self]
      | succ k =>
        change v i k.succ - (v i 0 / v p 0) * v p k.succ = v i k.succ - c • v p k.succ
        rw [Algebra.smul_def,hc]
    rw [e]
    exact S.sub_mem (hv i) (S.smul_mem c (hv p))
  refine ⟨Nat.succ_le_succ hg.width, ?_, ?_, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact hv p
    | succ j => exact lift_member ht (hg.member j)
  · intro i j
    cases j using Fin.cases with
    | zero => exact hq i
    | succ j => exact hg.integral i j
  · intro i k
    simp only [Frame.addPivot]
    rw [Fin.sum_univ_succ]
    cases k using Fin.cases with
    | zero => simp [ratios,Computation.table,Computation.primitive,div_mul_cancel₀ _ hp]
    | succ k =>
      change v i k.succ = q i * v p k.succ + ∑ j, g.coeff i j * g.vector j k
      rw [← hg.recover]
      change v i k.succ = q i * v p k.succ + (v i k.succ - q i * v p k.succ)
      exact (add_sub_cancel _ _).symm
  · intro x hx j
    simp only [Frame.addPivot] at hx
    have hz := hx 0
    rw [Fin.sum_univ_succ] at hz
    simp only [Fin.cons_zero,Fin.cons_succ,mul_zero,Finset.sum_const_zero,add_zero] at hz
    have h0 := (mul_eq_zero.mp hz).resolve_right hp
    cases j using Fin.cases with
    | zero => exact h0
    | succ j =>
      apply hg.independent (fun j => x j.succ) _ j
      intro k
      have hk := hx k.succ
      rw [Fin.sum_univ_succ] at hk
      simpa only [Fin.cons_zero,Fin.cons_succ,h0,zero_mul,zero_add] using hk

/-- Every returned generator belongs to the supplied column module. The coefficient
rows are integral, recover all input columns, and the basis is independent over K. -/
theorem eliminate_sound (O K : Type*) [CommRing O] [IsDomain O] [ValuationRing O] [Field K]
    [Algebra O K] [IsFractionRing O K] (w m : ℕ) (v : Fin m → Fin w → K) :
    Sound O v (eliminate O K w m v).value := by
  induction w generalizing m with
  | zero =>
    exact ⟨le_rfl, fun j => j.elim0, fun _ j => j.elim0, fun _ k => k.elim0, fun _ _ j => j.elim0⟩
  | succ w ih =>
    cases m with
    | zero =>
      exact ⟨Nat.zero_le _, fun j => j.elim0, fun i => i.elim0, fun i => i.elim0, fun _ _ j => j.elim0⟩
    | succ m =>
      let p := (pivot O K m (fun i => v i 0)).value
      have hmax (i) := pivot_max O K m (fun i => v i 0) i
      by_cases h : v p 0 = 0
      · have hz (i) : v i 0 = 0 := by
          apply (ValuationRing.valuation O K).zero_iff.mp
          have hh : ValuationRing.valuation O K (v i 0) ≤ ValuationRing.valuation O K (v p 0) := hmax i
          simpa [h] using hh
        have same : (lesser O K (v p 0) 0).value = true := by simp [lesser,Computation.primitive,h]
        change Sound O v (if (lesser O K (v p 0) 0).value then _ else _ : Computation (Frame K (w+1) (m+1))).value
        rw [if_pos same]
        exact skip_sound v hz _ (ih _ _)
      · have same : (lesser O K (v p 0) 0).value ≠ true := by
          change ¬ decide (ValuationRing.valuation O K (v p 0) ≤ ValuationRing.valuation O K 0) = true
          simpa using h
        change Sound O v (if (lesser O K (v p 0) 0).value then _ else _ : Computation (Frame K (w+1) (m+1))).value
        rw [if_neg same]
        exact pivot_sound v p h (fun i => pivot_ratio O K _ _ h (hmax i)) _ (ih _ _)

end Paper7.TreeDescent.Elimination

#print axioms Paper7.TreeDescent.Elimination.eliminate_sound
