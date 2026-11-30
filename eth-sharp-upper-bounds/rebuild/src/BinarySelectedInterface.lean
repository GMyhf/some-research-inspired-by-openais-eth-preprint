import BinaryCodeConstruct

namespace ETHSharpOuter.BinaryCode
open ETHSharpOuter.BinaryTanner ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryWalsh
open ETHSharpOuter.ETHSharpWalsh.Cayley ETHSharpOuter.ETHSharpWalsh.WalshExistence

def selectedChecks (m B : ℕ) (hm : 0<m) (hB : 0<B)
    (s : Fin (degree m B) → Cube (dimension m B))
    (Q : BinaryLocal.Matrix (localRows m B) (degree m B)) : Rows m B → Fin m → Bool :=
  shortRows (actualRows (graph s) Q) (embedColumns m B hm hB)

theorem selected_row_sparsity (m B : ℕ) (hm : 0<m) (hB : 0<B)
    (s : Fin (degree m B) → Cube (dimension m B))
    (Q : BinaryLocal.Matrix (localRows m B) (degree m B)) (r : Rows m B) :
    BinaryTanner.weight (selectedChecks m B hm hB s Q r) ≤ degreeBound m B := by
  apply (shortRows_weight_le _ _ r).trans
  have h := actualRows_weight_bound (graph s) Q r
  exact (by simpa using h : BinaryTanner.weight (actualRows (graph s) Q r) ≤ degree m B).trans (degree_le_bound m B)

/-- The physical graph-search state may emit any matrix passing the Walsh check.
The local kernel certificate also depends only on the returned bits, not on
an implementation's exact visitation order. -/
theorem selected_code_distance (m B : ℕ) (hm : 0<m) (hB : 0<B)
    (s : Fin (degree m B) → Cube (dimension m B))
    (Q : BinaryLocal.Matrix (localRows m B) (degree m B))
    (hg : Good (gapDenom m B) s)
    (lok : BinaryLocal.good (BinaryLocal.forbiddenSmall (degree m B)
      (BinaryLocal.localCut (degree m B) B (logSize m))) Q)
    (w : Fin m → Bool) (hw : IsCodeword (selectedChecks m B hm hB s Q) w)
    (hw0 : w ≠ zeroWord) : m ≤ distanceDenom m B * BinaryTanner.weight w := by
  have hp := gapDenom_pos m hB
  have mg := hasMixing_of_smallWalsh s (1/(gapDenom m B:ℝ)) (by positivity)
    ((good_iff_smallWalsh hp s).mp hg)
  have lq : HasRelativeDistance Q (1/(BinaryLocal.localDenom B (logSize m):ℝ)) := by
    intro u hu hn
    have hpos : 0 < BinaryLocal.weight u := by
      obtain ⟨i,t⟩ := Function.ne_iff.mp hn
      exact Finset.card_pos.mpr ⟨i, by simp [zeroWord] at t; simpa using t⟩
    have hcut : BinaryLocal.localCut (degree m B) B (logSize m) ≤ BinaryLocal.weight u := by
      by_contra! lt_
      have mem : u ∈ BinaryLocal.forbiddenSmall (degree m B) (BinaryLocal.localCut (degree m B) B (logSize m)) := by simp [BinaryLocal.forbiddenSmall,hpos,lt_]
      obtain ⟨r,reject⟩ := lok u mem
      exact reject (hu r)
    simp only [Fintype.card_fin]
    change (1/(BinaryLocal.localDenom B (logSize m):ℝ))*(degree m B:ℝ) ≤ (BinaryLocal.weight u:ℝ)
    rw [one_div,mul_comm,←div_eq_mul_inv]
    exact (cut_ge _ _ _ (degree_pos hm hB) hB (logSize_pos m)).trans (by exact_mod_cast hcut)
  have hv : 0 < Fintype.card (Cube (dimension m B)) := Fintype.card_pos
  have he : 0 < Fintype.card (Fin (degree m B)) := by simpa using degree_pos hm hB
  have δp : (0:ℝ)≤1/(BinaryLocal.localDenom B (logSize m):ℝ) := by positivity
  have h := shortened_distance (graph s) Q (embedColumns m B hm hB)
    hv he δp lq mg w hw hw0
  have pp : (0:ℝ)<distanceDenom m B := by exact_mod_cast distanceDenom_pos m hB
  have lo : (m:ℝ) ≤ (2:ℝ)^dimension m B * degree m B := by
    exact_mod_cast graph_edge_lower hm hB
  have eq_ : (1/(BinaryLocal.localDenom B (logSize m):ℝ)) *
      ((1/(BinaryLocal.localDenom B (logSize m):ℝ))-1/(gapDenom m B:ℝ)) = 1/(distanceDenom m B:ℝ) := by
    simpa [BinaryLocal.localDenom,Nat.cast_mul] using relative_fraction m hB
  simp only [cube_card,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  have hr : ((2:ℝ)^dimension m B * degree m B) *
      ((1/(BinaryLocal.localDenom B (logSize m):ℝ))*((1/(BinaryLocal.localDenom B (logSize m):ℝ))-1/(gapDenom m B:ℝ))) ≤ BinaryTanner.weight w := by
    simpa only [mul_assoc] using h
  rw [eq_] at hr
  have hh := (mul_le_mul_of_nonneg_right lo (by positivity : 0≤1/(distanceDenom m B:ℝ))).trans hr
  have hh' : (m:ℝ)/(distanceDenom m B:ℝ) ≤ BinaryTanner.weight w := by
    simpa [div_eq_mul_inv] using hh
  have hk := (div_le_iff₀ pp).mp hh'
  exact_mod_cast (show (m:ℝ) ≤ (distanceDenom m B:ℝ)*BinaryTanner.weight w by linarith only [hk])


#print axioms selected_row_sparsity
#print axioms selected_code_distance
end ETHSharpOuter.BinaryCode

