import BinaryTannerDistance
import BinaryLocalVolume

namespace ETHSharpOuter.BinaryCode
open ETHSharpOuter.BinaryLocal
open ETHSharpOuter.BinaryTanner

theorem cut_ge (d B μ : ℕ) (dp : 0<d) (bp : 0<B) (mp : 0<μ) :
    (d:ℝ)/(localDenom B μ:ℝ) ≤ localCut d B μ := by
  have pos : 0 < localDenom B μ := by unfold localDenom; positivity
  have h := Nat.lt_mul_div_succ (d-1) pos
  change d-1 < localDenom B μ * localCut d B μ at h
  have hh : d ≤ localDenom B μ * localCut d B μ := by omega
  apply (div_le_iff₀ (by exact_mod_cast pos)).mpr
  simpa [mul_comm] using (show (d:ℝ) ≤ localDenom B μ*localCut d B μ by exact_mod_cast hh)

theorem localRank_distance (d B μ rank : ℕ) (dp : 0<d) (bp : 0<B) (mp : 0<μ)
    (hit : searchRank (localCount d B) d (localCut d B μ) = some rank) :
    HasRelativeDistance (matrixAt (localCount d B) d rank) (1/(localDenom B μ:ℝ)) := by
  have okay := (searchRank_sound _ _ _ _ hit).2
  intro w hw hw0
  have hp : 0 < BinaryLocal.weight w := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw0
    exact Finset.card_pos.mpr ⟨i, by simp [zeroWord] at hi; simpa using hi⟩
  have h : localCut d B μ ≤ BinaryLocal.weight w := by
    by_contra! small
    have mem : w ∈ forbiddenSmall d (localCut d B μ) := by simp [forbiddenSmall,hp,small]
    obtain ⟨r,no⟩ := okay w mem
    exact no (hw r)
  have eq_ : BinaryTanner.weight w = BinaryLocal.weight w := rfl
  rw [eq_]
  simp only [Fintype.card_fin]
  calc
    _ = (d:ℝ)/(localDenom B μ:ℝ) := by rw [one_div,mul_comm,div_eq_mul_inv]
    _ ≤ localCut d B μ := cut_ge d B μ dp bp mp
    _ ≤ _ := by exact_mod_cast h

#print axioms localRank_distance
end ETHSharpOuter.BinaryCode


