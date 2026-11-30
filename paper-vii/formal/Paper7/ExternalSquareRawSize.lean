import Paper7.AlgebraLargeGrid

/-! Count the actual independent table entries of the square, and express
both source lower-bound functions relative to that count. -/

noncomputable section

namespace Paper7.BalancedFactors.Square.RawSize

open EuclideanCuts Filter Grid Finset
open scoped BigOperators Topology Classical

abbrev Incident {n : ℕ} (v : Vertex n) := {t : Edge n × Bool // ends t.1 t.2 = v}

def localLabels {n : ℕ} (v : Vertex n) (q : ℕ) :
    Local (fun _ : Edge n => q) ends v ≃ (Incident v → Fin q) where
  toFun a t := a t.val.1 t.val.2 t.property
  invFun x e b h := x ⟨(e,b),h⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def axis {n : ℕ} : Edge n → Bool
  | .inl _ => false
  | .inr _ => true

private theorem same_edge {n : ℕ} {e f : Edge n} {b : Bool} (h : axis e = axis f)
    (atVertex : ends e b = ends f b) : e = f := by
  rcases e with ⟨i,j⟩ | ⟨i,j⟩ <;> rcases f with ⟨k,l⟩ | ⟨k,l⟩ <;> cases b <;>
    simp_all [axis,ends,Grid.target,Grid.source]

theorem valence {n : ℕ} (v : Vertex n) : Fintype.card (Incident v) ≤ 4 := by
  let code (i : Incident v) : Bool × Bool := (axis i.val.1,i.val.2)
  have injective : Function.Injective code := by
    rintro ⟨⟨e,b⟩,he⟩ ⟨⟨f,c⟩,hf⟩ eq
    obtain ⟨isAxis,sideEq⟩ := Prod.mk.inj eq
    change b = c at sideEq
    subst c
    exact Subtype.ext (Prod.ext (same_edge isAxis (he.trans hf.symm)) rfl)
  simpa using Fintype.card_le_of_injective code injective

def entries (n q : ℕ) := Nat.card (SlotVar (@ends n) (fun _ => q))

theorem count (n q : ℕ) : entries n q = ∑ v : Vertex n, q ^ Fintype.card (Incident v) := by
  rw [entries,Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fintype.card_congr (localLabels v q),Fintype.card_fun,Fintype.card_fin]

theorem bounds {n q : ℕ} (nPos : 0 < n) (qPos : 0 < q) (sideLe : n+1 ≤ q) :
    q ≤ entries n q ∧ entries n q ≤ q^6 := by
  let e : Edge n := .inl (0,⟨0,nPos⟩)
  let v := ends e false
  have degPos : 1 ≤ Fintype.card (Incident v) := Fintype.card_pos_iff.mpr ⟨⟨(e,false),rfl⟩⟩
  rw [count]
  constructor
  · exact (show q ≤ q ^ Fintype.card (Incident v) by
      simpa using Nat.pow_le_pow_right qPos degPos).trans
        (Finset.single_le_sum (f := fun a : Vertex n => q ^ Fintype.card (Incident a))
          (fun _ _ => Nat.zero_le _) (mem_univ v))
  · calc
      _ ≤ ∑ _v : Vertex n, q^4 := sum_le_sum (fun v _ => Nat.pow_le_pow_right qPos (valence v))
      _ = (n+1)^2 * q^4 := by simp [Vertex,pow_two]
      _ ≤ q^2 * q^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sideLe 2)
      _ = q^6 := by ring

/-- The scheduled side and the original full side both meet the genuine
cardinality bounds at every sufficiently large input alphabet. -/
theorem original_shapes : ∀ᶠ q : ℕ in atTop,
    let n := side (logDim q) - 2 + 1
    (0 < n ∧ n+1 ≤ q) ∧ (0 < q-1 ∧ q-1+1 ≤ q) := by
  have grows : Tendsto logDim atTop atTop := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [grows.eventually eventual_side,eventually_ge_atTop 2] with q h hq
  obtain ⟨large,sideLarge,_⟩ := h
  let w := logDim q
  have one : 1 ≤ w := by change 128 ≤ w at large; linarith
  have logOne : 1 ≤ logarithm w := by
    have H := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
      (by linarith : 2 ≤ 2+w)
    simpa [logarithm] using H
  have divOne : 1 ≤ divisor w := Real.one_le_rpow logOne (by norm_num)
  have tentativeNonneg : 0 ≤ tentative w := div_nonneg (Real.sqrt_nonneg _) (by change 0 ≤ 16*divisor w; linarith)
  have sideLe : (side w : ℝ) ≤ w := calc
    _ ≤ tentative w := Nat.floor_le tentativeNonneg
    _ ≤ Real.sqrt w := div_le_self (Real.sqrt_nonneg _) (show 1 ≤ 16*divisor w by linarith)
    _ ≤ w := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith [sq_nonneg (w-1)]⟩
  have widthLe : w ≤ q := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity : (0:ℝ)<q)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
  have all : side w ≤ q := by exact_mod_cast sideLe.trans widthLe
  change 2 ≤ side w at sideLarge
  change (0 < side w-2+1 ∧ side w-2+1+1 ≤ q) ∧ (0 < q-1 ∧ q-1+1 ≤ q)
  omega

#print axioms valence
#print axioms count
#print axioms bounds
#print axioms original_shapes

end Paper7.BalancedFactors.Square.RawSize
