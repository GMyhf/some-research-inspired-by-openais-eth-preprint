import Paper7.AlgebraTreePreprocess
import Batteries.Tactic.OpenPrivate

/-! Semantic correctness of the charged variable-rank preprocessing, including the
integral root readout and every specified quotient of the valuation ring. -/

namespace Paper7.TreeDescent.Elimination

open scoped BigOperators
open private bilinear_reachable bilinear_synthesis from Paper7.AlgebraTreeDescent

variable {O K : Type*} [CommRing O] [Field K] [Algebra O K]

structure Works (O : Type u) [CommRing O] [Algebra O K] {t : Shape} (d : t.Tables K)
    (T : Prepared K t) : Prop where
  width : T.rank ≤ t.width
  member : ∀ j, T.gen j ∈ Submodule.span O (Set.range (TreeDescent.state t d))
  lift : ∃ U : Ranked O t T.rank, U.applyMap (algebraMap O K) = T.coeffs
  factor : ∀ x, TreeDescent.state t d x = Fintype.linearCombination K T.gen (T.coeffs.state x)

private theorem frame_factor {w m : ℕ} {v : Fin m → Fin w → K} {g : Frame K w m}
    (h : Sound O v g) (i : Fin m) : v i = Fintype.linearCombination K g.vector (g.coeff i) := by
  funext k
  simpa only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h.recover i k

variable (O K) [IsDomain O] [ValuationRing O] [IsFractionRing O K]

theorem preprocess_works (t : Shape) (d : t.Tables K) : Works O d (preprocess O K t d).value := by
  induction t with
  | leaf a w =>
    let g := (eliminate O K w a d).value
    have hg : Sound O d g := eliminate_sound O K w a d
    choose c hc using hg.integral
    change Works O d ⟨g.rank,g.vector,.leaf g.coeff⟩
    refine ⟨hg.width, hg.member, ⟨.leaf c,?_⟩, fun x => frame_factor hg x⟩
    have he : (fun i j => algebraMap O K (c i j)) = g.coeff := funext (fun i => funext (hc i))
    exact congrArg (fun z => Ranked.leaf (w:=w) z) he
  | join w l r hl hr =>
    let L := (preprocess O K l d.1).value
    let R := (preprocess O K r d.2.1).value
    let A := (columns d.2.2 L.gen R.gen).value
    let g := (eliminate O K w (L.rank*R.rank) A).value
    have hL : Works O d.1 L := hl _
    have hR : Works O d.2.1 R := hr _
    have hg : Sound O A g := eliminate_sound O K _ _ A
    choose c hc using hg.integral
    obtain ⟨U,hU⟩ := hL.lift
    obtain ⟨V,hV⟩ := hR.lift
    change Works O d ⟨g.rank,g.vector,.join L.coeffs R.coeffs (fun i => g.coeff (finProdFinEquiv i))⟩
    refine ⟨hg.width, ?_, ⟨.join U V (fun i => c (finProdFinEquiv i)),?_⟩, ?_⟩
    · let μ := (tensorMap d.2.2).restrictScalars₁₂ O O
      have inc : Submodule.span O (Set.range A) ≤ Submodule.span O (Set.range (TreeDescent.state (.join w l r) d)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        let z : Fin L.rank × Fin R.rank := finProdFinEquiv.symm i
        have eqv : A i = μ (L.gen z.1) (R.gen z.2) := by
          simpa only [z,Equiv.apply_symm_apply] using columns_value d.2.2 L.gen R.gen z
        rw [eqv]
        exact bilinear_reachable μ (TreeDescent.state l d.1) (TreeDescent.state r d.2.1)
          (hL.member z.1) (hR.member z.2)
      exact fun j => inc (hg.member j)
    · simp only [Ranked.applyMap,hU,hV]
      have he : (fun i : Fin L.rank × Fin R.rank => fun j => algebraMap O K (c (finProdFinEquiv i) j)) =
          (fun i j => g.coeff (finProdFinEquiv i) j) := funext (fun i => funext (hc _))
      rw [he]
    · rintro ⟨x,y⟩
      change (tensorMap d.2.2) (TreeDescent.state l d.1 x) (TreeDescent.state r d.2.1 y) = _
      rw [hL.factor,hR.factor]
      apply bilinear_synthesis (tensorMap d.2.2) L.gen R.gen g.vector
        (fun i => g.coeff (finProdFinEquiv i)) _ (L.coeffs.state x) (R.coeffs.state y)
      intro i j
      exact (columns_value d.2.2 L.gen R.gen (i,j)).symm.trans (frame_factor hg _)

/-- The exact computed table entries admit integral lifts. If the given root
outputs are integral, so are its computed generator evaluations. The same table
therefore realizes those outputs under every specified scalar reduction. -/
theorem preprocess_reduce (t : Shape) (d : t.Tables K) (root : Fin t.width)
    (P : t.Index → O) (hint : ∀ x, TreeDescent.state t d x root = algebraMap O K (P x)) :
    let T := (preprocess O K t d).value
    ∃ (U : Ranked O t T.rank) (a : Fin T.rank → O),
      U.applyMap (algebraMap O K) = T.coeffs ∧ (∀ j, algebraMap O K (a j) = T.gen j root) ∧
      (∀ x, ∑ j, U.state x j * a j = P x) ∧
      ∀ (S : Type*) [CommRing S] (φ : O →+* S) (x : t.Index),
        ∑ j, (U.applyMap φ).state x j * φ (a j) = φ (P x) := by
  let T := (preprocess O K t d).value
  have hT : Works O d T := preprocess_works O K t d
  obtain ⟨U,hu⟩ := hT.lift
  let ev : (Fin t.width → K) →ₗ[O] K := LinearMap.proj root
  let I := LinearMap.range (Algebra.linearMap O K)
  have hm : Submodule.span O (Set.range (TreeDescent.state t d)) ≤ I.comap ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨P x,(hint x).symm⟩
  choose a ha using fun j => (show ∃ u : O, algebraMap O K u = T.gen j root from hm (hT.member j))
  have same (x : t.Index) : ∑ j, U.state x j * a j = P x := by
    apply IsFractionRing.injective O K
    rw [map_sum,←hint,hT.factor,Fintype.linearCombination_apply]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_mul,ha,←hu,Ranked.state_map]
  exact ⟨U,a,hu,ha,same,fun S _ φ x => by
    simp only [Ranked.state_map,←map_mul,←map_sum]
    exact congrArg φ (same x)⟩

end Paper7.TreeDescent.Elimination

#print axioms Paper7.TreeDescent.Elimination.preprocess_works
#print axioms Paper7.TreeDescent.Elimination.preprocess_reduce
