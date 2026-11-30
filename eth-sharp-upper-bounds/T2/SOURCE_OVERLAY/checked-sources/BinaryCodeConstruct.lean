import BinarySparseCodeBounds
import BinaryLocalDistanceBridge
import BinaryTannerShorten
import RankedBinaryWalsh

namespace ETHSharpOuter.BinaryCode
open BinaryCodeParams BinaryTanner BinaryLocal BinaryWalsh
open ETHSharpOuter.ETHSharpWalsh.Cayley

abbrev Rows (m B : ℕ) := (Cube (dimension m B) × Fin (localRows m B)) ⊕
  (Cube (dimension m B) × Fin (localRows m B))

def graphRank (m B : ℕ) : ℕ :=
  (rankedShift (dimension m B) (degree m B) (gapDenom m B)).getD 0
def localRank (m B : ℕ) : ℕ :=
  (searchRank (localRows m B) (degree m B) (localCut (degree m B) B (logSize m))).getD 0

def binaryGraph (m B : ℕ) := graph (shiftAt (dimension m B) (degree m B) (graphRank m B))
def binaryLocal (m B : ℕ) := matrixAt (localRows m B) (degree m B) (localRank m B)

private def cubeEquiv (r : ℕ) : Fin (2^r) ≃ Cube r :=
  (wordRank r).symm.trans (Equiv.piCongrRight (fun _ => bitF2))

def edgeEquiv (r D : ℕ) : Fin (2^r*D) ≃ Cube r × Fin D :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (cubeEquiv r) (Equiv.refl _))

def embedColumns (m B : ℕ) (hm : 0<m) (hB : 0<B) : Fin m ↪ Cube (dimension m B) × Fin (degree m B) :=
  (Fin.castLEEmb (graph_edge_lower hm hB)).trans (edgeEquiv _ _).toEmbedding

/-- Actual ordered physical-column row coefficients. A row's position already
carries its left/right side, vertex and local-row index. -/
def positiveRows (m B : ℕ) (hm : 0<m) (hB : 0<B) : Rows m B → Fin m → Bool :=
  shortRows (actualRows (binaryGraph m B) (binaryLocal m B)) (embedColumns m B hm hB)

theorem graphRank_isSome (m B : ℕ) (hm : 0<m) (hB : 0<B) :
    rankedShift (dimension m B) (degree m B) (gapDenom m B) = some (graphRank m B) := by
  have hp := gapDenom_pos m hB
  have d : dimension m B = 0 ∨ 8*gapDenom m B^2*(dimension m B+1) ≤ degree m B := by
    by_cases he : dimension m B=0
    · exact Or.inl he
    · exact Or.inr (walsh_degree_bound hm hB he)
  obtain ⟨rank,h⟩ := rankedShift_complete _ _ _ hp d
  unfold graphRank
  simp [h]

theorem localRank_isSome (m B : ℕ) (hm : 0<m) (hB : 0<B) :
    searchRank (localRows m B) (degree m B) (localCut (degree m B) B (logSize m)) =
      some (localRank m B) := by
  obtain ⟨rank,h⟩ := manuscript_local_search_complete _ B (logSize m) (degree_pos hm hB) hB
    (logSize_pos m) (degree_le_power m B)
  unfold localRank localRows at *
  simp [h]

theorem row_count (n m B : ℕ) (hn : 0<n) (hm : 0<m) (hB : 0<B) (hmb : m ≤ n*B) :
    Fintype.card (Rows m B) ≤ 3*n := by
  have h := totalRows_le hn hm hB hmb
  simpa [Rows,totalRows,Fintype.card_sum,Fintype.card_prod,cube_card,Nat.two_mul,Nat.add_mul] using h

theorem row_sparsity (m B : ℕ) (hm : 0<m) (hB : 0<B) (r : Rows m B) :
    BinaryTanner.weight (positiveRows m B hm hB r) ≤ degreeBound m B := by
  apply (shortRows_weight_le _ _ r).trans
  have h := actualRows_weight_bound (binaryGraph m B) (binaryLocal m B) r
  exact (by simpa using h : BinaryTanner.weight (actualRows (binaryGraph m B) (binaryLocal m B) r) ≤ degree m B).trans (degree_le_bound m B)

/-- The ranked binary graph and local-matrix searches really yield the
paper's shortened Boolean parity code. No supplied graph or code oracle. -/
theorem positiveRows_distance (m B : ℕ) (hm : 0<m) (hB : 0<B) (w : Fin m → Bool)
    (hw : IsCodeword (positiveRows m B hm hB) w) (hw0 : w ≠ zeroWord) :
    m ≤ distanceDenom m B * BinaryTanner.weight w := by
  have hp := gapDenom_pos m hB
  have mg := (rankedShift_sound _ _ _ _ hp (graphRank_isSome m B hm hB)).2
  have lq := localRank_distance (degree m B) B (logSize m) (localRank m B) (degree_pos hm hB)
    hB (logSize_pos m) (localRank_isSome m B hm hB)
  have hv : 0 < Fintype.card (Cube (dimension m B)) := Fintype.card_pos
  have he : 0 < Fintype.card (Fin (degree m B)) := by simpa using degree_pos hm hB
  have δp : (0:ℝ)≤1/(localDenom B (logSize m):ℝ) := by positivity
  have h := shortened_distance (binaryGraph m B) (binaryLocal m B) (embedColumns m B hm hB)
    hv he δp lq mg w hw hw0
  have pp : (0:ℝ)<distanceDenom m B := by exact_mod_cast distanceDenom_pos m hB
  have lo : (m:ℝ) ≤ (2:ℝ)^dimension m B * degree m B := by
    exact_mod_cast graph_edge_lower hm hB
  have eq_ : (1/(localDenom B (logSize m):ℝ)) *
      ((1/(localDenom B (logSize m):ℝ))-1/(gapDenom m B:ℝ)) = 1/(distanceDenom m B:ℝ) := by
    simpa [localDenom,Nat.cast_mul] using relative_fraction m hB
  simp only [cube_card,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  have hr : ((2:ℝ)^dimension m B * degree m B) *
      ((1/(localDenom B (logSize m):ℝ))*((1/(localDenom B (logSize m):ℝ))-1/(gapDenom m B:ℝ))) ≤ BinaryTanner.weight w := by
    simpa only [mul_assoc] using h
  rw [eq_] at hr
  have hh := (mul_le_mul_of_nonneg_right lo (by positivity : 0≤1/(distanceDenom m B:ℝ))).trans hr
  have hh' : (m:ℝ)/(distanceDenom m B:ℝ) ≤ BinaryTanner.weight w := by
    simpa [div_eq_mul_inv] using hh
  have hk := (div_le_iff₀ pp).mp hh'
  exact_mod_cast (show (m:ℝ) ≤ (distanceDenom m B:ℝ)*BinaryTanner.weight w by linarith only [hk])

theorem degreeBound_exact (m B : ℕ) :
    degreeBound m B = 320000*B^2*(Nat.log 2 m+1)^3 := by
  simp only [degreeBound,gapDenom,logSize]
  ring

theorem exact_initial_code (n m B : ℕ) (hn : 0<n) (hm : 0<m) (hB : 0<B) (hmb : m≤n*B) :
    let Q := positiveRows m B hm hB
    Fintype.card (Rows m B) ≤ 3*n ∧
    (∀ r, BinaryTanner.weight (Q r) ≤ 320000*B^2*(Nat.log 2 m+1)^3) ∧
    ∀ w : Fin m → Bool, IsCodeword Q w → w ≠ zeroWord →
      m ≤ (20000*B^2*(Nat.log 2 m+1)^2)*BinaryTanner.weight w := by
  dsimp only
  refine ⟨row_count _ _ _ hn hm hB hmb,?_,?_⟩
  · intro r
    rw [←degreeBound_exact]
    exact row_sparsity _ _ hm hB r
  · intro w hw h0
    exact positiveRows_distance _ _ hm hB w hw h0

#print axioms exact_initial_code
#print axioms graphRank_isSome
#print axioms localRank_isSome
#print axioms row_count
#print axioms row_sparsity
#print axioms positiveRows_distance
end ETHSharpOuter.BinaryCode


