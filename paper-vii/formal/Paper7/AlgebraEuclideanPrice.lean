import Paper7.AlgebraEuclideanNetwork

/-! The finite Euclidean price theorem for border sums, and its cut-counted
consequence, from the four fixed-format spectral price laws. -/

namespace Paper7.EuclideanCuts

open Finset
open scoped BigOperators

variable {V E K : Type*} [Fintype E] [DecidableEq E] [Field K]

/-- All ordinary sums with independently prescribed cut and rank per summand. -/
def sumClass {J : Type} [Fintype J] (p : E → Bool → V) (q : E → ℕ)
    (cuts : J → V → Bool) (rank : J → ℕ) : Set (Tensor q K) :=
  {T | ∃ Y : J → Tensor q K, (∀ j,(cutMatrix q (cutOwner p (cuts j)) (Y j)).rank≤rank j) ∧ T=∑ j,Y j}

noncomputable def deficit (B L W δ : ℝ) : ℝ := (2:ℝ)^(-(max (B-L) 0)^2/(W*δ))

/-- GE1, including arbitrary repeated cuts and Zariski limits of ordinary sums. -/
theorem border_inequality {J : Type} [Fintype J] {δ : ℝ} (P : Prices E K δ) (hd : 0<δ)
    (p : E → Bool → V) (q : E → ℕ) (hq : ∀e,1≤q e) (hW : 0<∑ e,logDim (q e))
    (cuts : J → V → Bool) (rank : J → ℕ) (hr : ∀j,1≤rank j)
    (T : Tensor q K) (ε : ℝ) (high : (2:ℝ)^((2*(∑ e,logDim (q e))-ε)/δ) ≤ P.value q T)
    (hT : Border (sumClass p q cuts rank) T) :
    (2:ℝ)^(-ε/δ) ≤ ∑ j, deficit (magnitude p (cuts j) (fun e => logDim (q e))) (logDim (rank j))
      (∑ e,logDim (q e)) δ := by
  let W := ∑ e,logDim (q e)
  let C (j : J) := deficit (magnitude p (cuts j) (fun e => logDim (q e))) (logDim (rank j)) W δ
  let base := (2:ℝ)^(2*W/δ)
  have hbase : 0<base := Real.rpow_pos_of_pos (by norm_num) _
  have hsum : P.value q T ≤ base*(∑ j,C j) := by
    apply P.closed q _ _ _ hT
    rintro _ ⟨Y,hY,rfl⟩
    apply (P.ordinary q J Y).trans
    rw [mul_sum]
    apply sum_le_sum; intro j _
    apply (cut_value P hd p q hq hW (cuts j) (Y j) (rank j) (hr j) (hY j)).trans_eq
    dsimp only [base,C,deficit,W]
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  change (2:ℝ)^((2*W-ε)/δ) ≤ P.value q T at high
  have hp : (2:ℝ)^((2*W-ε)/δ) = base*(2:ℝ)^(-ε/δ) := by
    dsimp only [base]; rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; congr 1; ring
  rw [hp] at high
  exact (mul_le_mul_iff_right₀ hbase).mp (high.trans hsum)

/-- GE1's uniform corollary. The conclusion itself guarantees a nonnegative
radicand even if a caller starts with an arbitrary real `ε`. -/
theorem uniform_of_weighted {J : Type*} [Fintype J] [Nonempty J]
    (B L W δ ε : ℝ) (hW : 0<W) (hd : 0<δ) (Bj Lj : J → ℝ)
    (hB : ∀j,B≤Bj j) (hL : ∀j,Lj j≤L)
    (ineq : (2:ℝ)^(-ε/δ) ≤ ∑ j, deficit (Bj j) (Lj j) W δ) :
    B-Real.sqrt (W*(ε+δ*Real.logb 2 (Fintype.card J))) ≤ L := by
  let k : ℝ := Fintype.card J
  have hk : 0<k := Nat.cast_pos.mpr Fintype.card_pos
  let g := max (B-L) 0
  have hg : 0≤g := le_max_right _ _
  have common (j : J) : deficit (Bj j) (Lj j) W δ ≤ (2:ℝ)^(-g^2/(W*δ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply div_le_div_of_nonneg_right _ (mul_nonneg hW.le hd.le)
    apply neg_le_neg
    apply (sq_le_sq₀ hg (le_max_right _ _)).mpr
    exact max_le_max (sub_le_sub (hB j) (hL j)) le_rfl
  have ht : (2:ℝ)^(-ε/δ) ≤ k*(2:ℝ)^(-g^2/(W*δ)) := ineq.trans (by
    simpa [k] using sum_le_sum (s:=Finset.univ) (fun j _ => common j))
  rw [← Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1) hk,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)] at ht
  have he := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp ht
  field_simp [hW.ne',hd.ne'] at he
  have hs : g^2≤W*(ε+δ*Real.logb 2 k) := by nlinarith
  have hbound : g≤Real.sqrt (W*(ε+δ*Real.logb 2 k)) := by
    calc g = Real.sqrt (g^2) := (Real.sqrt_sq hg).symm
         _ ≤ _ := Real.sqrt_le_sqrt hs
  have hx : B-L≤g := le_max_left _ _
  change B-Real.sqrt (W*(ε+δ*Real.logb 2 k)) ≤ L
  linarith

/-- The independent-edge coefficient tensor has the exact external normalization. -/
theorem wire_inequality {J : Type} [Fintype J] {δ : ℝ} (P : Prices E K δ) (hd : 0<δ)
    (p : E → Bool → V) (q : E → ℕ) (hq : ∀e,1≤q e) (hW : 0<∑ e,logDim (q e))
    (cuts : J → V → Bool) (rank : J → ℕ) (hr : ∀j,1≤rank j)
    (hT : Border (sumClass p q cuts rank) (wireTensor q : Tensor q K)) :
    1 ≤ ∑ j, deficit (magnitude p (cuts j) (fun e => logDim (q e))) (logDim (rank j))
      (∑ e,logDim (q e)) δ := by
  simpa using border_inequality P hd p q hq hW cuts rank hr (wireTensor q) 0
    (by simp [P.wires q hq]) hT

/-- GE2. `A` is a finite set, so its cut multiplicities in the proof count
vertex colorings with distinct labels even on a multigraph. -/
theorem connected_wire_rank {V : Type} {E : Type*} [Fintype E] [DecidableEq E]
    {δ : ℝ} (P : Prices E K δ) (hd : 0<δ) (p : E → Bool → V) (r : V)
    (conn : ∀ v, Relation.ReflTransGen (Adj p) r v) (A : Finset (V → Bool))
    (q R b : ℕ) (hq : 2≤q) (hR : 1≤R) (hm : 0<Fintype.card E) (hb : 0<b)
    (eligible : ∀ c ∈ A, b≤(boundary p c).card)
    (hscale : 4*(Fintype.card E:ℝ)*δ*Real.logb 2 (8*Real.exp 1*Fintype.card E/b) ≤ logDim q)
    (hT : Border (sumClass p (fun _ => q) (fun c : A => c.1) (fun _ => R))
      (wireTensor (fun _ : E => q) : Tensor (fun _ => q) K)) :
    logDim q*Real.sqrt b/2 < logDim R := by
  classical
  have hw : 0<logDim q := Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1<q))
  have hm' : 0<(Fintype.card E:ℝ) := by exact_mod_cast hm
  have hsum : (∑ _:E, logDim q)=(Fintype.card E:ℝ)*logDim q := by simp
  have mag (c : V → Bool) : magnitude p c (fun _ => logDim q) = logDim q*Real.sqrt (boundary p c).card := by
    simp [magnitude,Real.sqrt_mul (by positivity : 0≤((boundary p c).card:ℝ)),Real.sqrt_sq hw.le,mul_comm]
  have h := wire_inequality P hd p (fun _ => q) (fun _ => show 1≤q from by omega) (hsum ▸ mul_pos hm' hw)
    (fun c : A => c.1) (fun _ => R) (fun _ => hR) hT
  apply rank_obstruction p r conn A _ _ _ b hw hd hm hb eligible hscale
  rw [← Finset.sum_attach A (fun c => penalty (logDim q) δ (logDim R) (Fintype.card E) (boundary p c).card)]
  simpa only [mag,hsum,deficit,penalty,Finset.univ_eq_attach] using h

#print axioms border_inequality
#print axioms uniform_of_weighted
#print axioms wire_inequality
#print axioms connected_wire_rank

end Paper7.EuclideanCuts
