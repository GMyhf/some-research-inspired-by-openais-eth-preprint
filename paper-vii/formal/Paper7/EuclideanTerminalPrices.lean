import Paper7.EuclideanGlobalRouting
import Paper7.EuclideanPlacementWidth
import Mathlib.Algebra.MvPolynomial.Rename

/-! The opposite sites use the same physical assignment as arbitrary signal
placements. The fixed normalized point supplies all four laws of the actual
Paper VII cut-price record in its original coefficient coordinates. -/

noncomputable section

namespace Paper7.CitedEuclidean

open SignalPrice EuclideanCuts EuclideanGaussianBridge
open scoped BigOperators Classical

variable {E K : Type*} [Fintype E] [DecidableEq E] [Nonempty E] [Field K]

def terminal (E : Type*) [Fintype E] [DecidableEq E] (i : Ends E) : Space E :=
  site ((Fintype.equivFin E).symm i.1) i.2

omit [Nonempty E] in
theorem occupied {dec : DecidableEq (Space E)} :
    @Finset.image _ _ dec (terminal E) Finset.univ = terminalSites E := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, terminalSites]
  constructor
  · rintro ⟨⟨i,b⟩,rfl⟩
    exact ⟨⟨(Fintype.equivFin E).symm i,b⟩,rfl⟩
  · rintro ⟨⟨e,b⟩,rfl⟩
    exact ⟨⟨(Fintype.equivFin E) e,b⟩,by simp [terminal]⟩

theorem terminals_vary : ∃ i j, terminal E i ≠ terminal E j := by
  let e := Classical.arbitrary E
  let i := (Fintype.equivFin E) e
  refine ⟨(i,false),(i,true),?_⟩
  intro same
  have h := original_opposite_dist E ((Fintype.equivFin E).symm i)
  change dist (terminal E (i,false)) (terminal E (i,true)) = 2 at h
  rw [same, dist_self] at h
  norm_num at h

def separatedEquiv (q : E → ℕ) (p : Ends E) :
    (terminalAxes q p).ix ≃ (productAxes (edgeAxes (fun i => q ((Fintype.equivFin E).symm i))
      (fun i b => (i,b))) p).ix where
  toFun a i b h := Fin.cast (congrArg (fun t : Ends E => q ((Fintype.equivFin E).symm t.1)) h.symm) a
  invFun f := f p.1 p.2 rfl
  left_inv _ := rfl
  right_inv f := by
    funext i b h
    subst p
    rfl

omit [Field K] in
private theorem same_indicator {P : Prop} (u v : Decidable P) (a b : K) :
    @ite K P u a b = @ite K P v a b := by rw [Subsingleton.elim u v]

omit [DecidableEq E] [Nonempty E] in
theorem wire_packed (q : E → ℕ) (z : SignalPrice.Labels (terminalAxes q)) :
    pack q (wireTensor (K := K) q) z =
      ∏ i : Fin (Fintype.card E), if z (i,false) = z (i,true) then 1 else 0 := by
  obtain ⟨y,rfl⟩ := (labels q).surjective z
  rw [pack_labels]
  refine ((Fintype.equivFin E).symm.prod_comp (fun e =>
    if y e false = y e true then (1 : K) else 0)).symm.trans ?_
  exact Finset.prod_congr rfl fun i _ => same_indicator _ _ _ _

theorem independent_terminal_price (P : Placed K (Space E)) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e) :
    P.price (terminal E) _ (pack q (wireTensor q)) = 2 * ∑ e, logDim (q e) := by
  letI : Nonempty (Fin (Fintype.card E)) := Nonempty.map (Fintype.equivFin E) inferInstance
  let n (i : Fin (Fintype.card E)) := q ((Fintype.equivFin E).symm i)
  let sep (i : Fin (Fintype.card E)) (b : Bool) := (i,b)
  have same : reindex (separatedEquiv q) (pack q (wireTensor (K := K) q)) = bonds n sep := by
    funext z
    unfold reindex
    rw [wire_packed, Fintype.prod_boole]
    exact same_indicator _ _ _ _
  rw [← reindex_price P (terminal E) (separatedEquiv q), same,
    bonds_price n sep P (terminal E) (fun i => hq _)]
  change (∑ i : Fin (Fintype.card E), dist (site ((Fintype.equivFin E).symm i) false)
    (site ((Fintype.equivFin E).symm i) true) * logDim (q ((Fintype.equivFin E).symm i))) = _
  simp only [original_opposite_dist]
  rw [← Finset.mul_sum, (Fintype.equivFin E).symm.sum_comp (fun e => logDim (q e))]

omit [Nonempty E] in
theorem terminal_motion {S : Type} (q : E → ℕ) (owner : E → Bool → S) (loc : S → Space E) :
    (∑ i : Ends E, dist (terminal E i) (loc (ownerOf owner i)) * logDim (q ((Fintype.equivFin E).symm i.1))) =
    ∑ e, logDim (q e) * (dist (site e false) (loc (owner e false)) + dist (site e true) (loc (owner e true))) := by
  rw [Fintype.sum_prod_type]
  rw [← (Fintype.equivFin E).symm.sum_comp (fun e => logDim (q e) *
    (dist (site e false) (loc (owner e false)) + dist (site e true) (loc (owner e true))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [terminal,ownerOf]
  ring

def terminalPoint (P : Placed K (Space E)) := (P.normalized (terminal E) terminals_vary).choose

def terminalValue (P : Placed K (Space E)) (q : E → ℕ) (T : EuclideanCuts.Tensor q K) : ℝ :=
  (terminalPoint P).value (terminalAxes q) (pack q T)

omit [DecidableEq E] [Nonempty E] in
theorem pack_nonzero {q : E → ℕ} {T : EuclideanCuts.Tensor q K} (h : T ≠ 0) : pack q T ≠ 0 := by
  intro zero
  apply h
  funext z
  exact (pack_labels q T z).symm.trans (congrFun zero (labels q z))

theorem value_of_nonzero (P : Placed K (Space E)) (q : E → ℕ) (T : EuclideanCuts.Tensor q K) (nz : T ≠ 0) :
    terminalValue P q T = (2:ℝ)^(P.price (terminal E) _ (pack q T) / EuclideanGaussian.premium E) := by
  have rep := (P.normalized (terminal E) terminals_vary).choose_spec _ _ (pack_nonzero nz)
  have widthEq := (congrArg P.width.value (occupied (E := E) (dec := fun a b => Classical.propDecidable (a = b)))).trans
    (terminal_premium E P.width)
  have scaled : P.price (terminal E) _ (pack q T) =
      EuclideanGaussian.premium E * Real.logb 2 (terminalValue P q T) :=
    rep.trans (congrArg (fun w => w * Real.logb 2 (terminalValue P q T)) widthEq)
  have positive : 0 < terminalValue P q T := zero_lt_one.trans_le
    ((terminalPoint P).one_le _ _ (pack_nonzero nz))
  rw [scaled, mul_div_cancel_left₀ _ (EuclideanGaussian.premium_pos E).ne', Real.rpow_logb (by norm_num) (by norm_num) positive]

omit [DecidableEq E] [Nonempty E] in
theorem pack_border (q : E → ℕ) {B : Set (EuclideanCuts.Tensor q K)} {T : EuclideanCuts.Tensor q K}
    (h : Border B T) : Border (pack q '' B) (pack q T) := by
  intro f vanishes
  have bound := h (MvPolynomial.rename (labels q).symm f) (by
    intro Y hY
    rw [MvPolynomial.eval_rename]
    exact vanishes (pack q Y) ⟨Y,hY,rfl⟩)
  rw [MvPolynomial.eval_rename] at bound
  exact bound

def cutPrices (P : Placed K (Space E)) : Prices E K (EuclideanGaussian.premium E) where
  value := terminalValue P
  ordinary q J _ T := by
    have add : pack q (∑ j, T j) = ∑ j, pack q (T j) := by
      funext z
      simp [pack, Finset.sum_apply]
    simpa only [terminalValue, add] using (terminalPoint P).ordinary (terminalAxes q) (fun j => pack q (T j))
  closed q B T b hb bounds := by
    have present : B.Nonempty := by
      by_contra empty
      have impossible := hb 1 (fun Y hY => (empty ⟨Y,hY⟩).elim)
      simp at impossible
    obtain ⟨Y,hY⟩ := present
    exact (terminalPoint P).sublevel _ (((terminalPoint P).nonneg _ _).trans (bounds Y hY))
      (pack_border q hb) (by rintro _ ⟨Z,hZ,rfl⟩; exact bounds Z hZ)
  wires q hq := by
    have notZero : (wireTensor (K := K) q) ≠ 0 := by
      intro zero
      have h := congrFun zero (fun e _ => (⟨0,hq e⟩ : Fin (q e)))
      simp [wireTensor] at h
    rw [value_of_nonzero P _ _ notZero, independent_terminal_price P q hq]
  route q _ S J _ _ _ n hn owner endpt loc F := by
    letI : Nonempty S := ⟨owner (Classical.arbitrary E) false⟩
    let T := contraction q n owner endpt F
    by_cases nz : T = 0
    · change terminalValue P q T ≤ _
      rw [nz]
      change (terminalPoint P).value _ (0 : Coeff K (terminalAxes q)) ≤ _
      rw [(terminalPoint P).zero]
      exact Real.rpow_nonneg (by norm_num) _
    · rw [value_of_nonzero P _ _ nz]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      apply div_le_div_of_nonneg_right _ (EuclideanGaussian.premium_pos E).le
      simpa only [terminal_motion] using routed n endpt P (terminal E) loc q hn owner F

#print axioms independent_terminal_price
#print axioms value_of_nonzero
#print axioms pack_border
#print axioms cutPrices

end Paper7.CitedEuclidean
