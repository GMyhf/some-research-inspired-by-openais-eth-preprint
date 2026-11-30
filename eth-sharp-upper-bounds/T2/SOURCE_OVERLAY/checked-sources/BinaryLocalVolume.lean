import RankedBinaryLocal
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

namespace ETHSharpOuter.BinaryLocal
open scoped BigOperators

def support {d : ℕ} (w : Word d) : Finset (Fin d) := Finset.univ.filter fun i => w i

theorem support_injective (d : ℕ) : Function.Injective (support (d:=d)) := by
  intro x y he
  funext i
  have hr := congrArg (fun s : Finset (Fin d) => i ∈ s) he
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  exact Bool.eq_iff_iff.mpr (Iff.of_eq hr)

theorem forbiddenSmall_volume (d r : ℕ) :
    (forbiddenSmall d r).card ≤ ∑ i ∈ Finset.range r, d.choose i := by
  classical
  let U := (Finset.range r).biUnion (fun i => (Finset.univ : Finset (Fin d)).powersetCard i)
  have hi : (forbiddenSmall d r).image support ⊆ U := by
    intro s hs
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hs
    have b : weight w < r := ((show 0<weight w ∧ weight w<r from by simpa [forbiddenSmall] using hw)).2
    have e : (support w).card = weight w := rfl
    exact Finset.mem_biUnion.mpr ⟨(support w).card,Finset.mem_range.mpr (e ▸ b),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
  have hCard := Finset.card_le_card hi
  rw [Finset.card_image_of_injective _ (support_injective d)] at hCard
  apply hCard.trans
  apply (Finset.card_biUnion_le).trans_eq
  simp [Finset.card_powersetCard]

theorem forbiddenSmall_dyadic (d h μ : ℕ) (cap : d ≤ 2^μ) :
    (forbiddenSmall d (h+1)).card ≤ 2^((μ+1)*h) := by
  apply (forbiddenSmall_volume d (h+1)).trans
  have each (j : ℕ) (hj : j ∈ Finset.range (h+1)) : d.choose j ≤ (2^μ)^h := by
    have hj' : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left cap j).trans
      (Nat.pow_le_pow_right (by positivity) hj'))
  calc
    _ ≤ ∑ j ∈ Finset.range (h+1), (2^μ)^h := Finset.sum_le_sum each
    _ = (h+1)*(2^μ)^h := by simp
    _ ≤ 2^h*(2^μ)^h := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h.lt_two_pow_self)
    _ = _ := by rw [←mul_pow, ←pow_succ']; ring_nf

def localDenom (B μ : ℕ) : ℕ := 100*B*μ
def localCut (d B μ : ℕ) : ℕ := (d-1)/localDenom B μ + 1
def localCount (d B : ℕ) : ℕ := (d-1)/(8*B)+1

theorem manuscript_local_budget (d B μ : ℕ) (dp : 0<d) (bp : 0<B)
    (mp : 0<μ) (cap : d≤2^μ) :
    (forbiddenSmall d (localCut d B μ)).card < 2^(localCount d B) := by
  let h := (d-1)/localDenom B μ
  let c := localCount d B
  have p : 0<8*B := by positivity
  have hlo : localDenom B μ*h < d := by
    have h' := Nat.div_mul_le_self (d-1) (localDenom B μ)
    change h*(localDenom B μ) ≤ d-1 at h'
    rw [mul_comm] at h'
    omega
  have chi : d ≤ 8*B*c := by
    have x := Nat.lt_mul_div_succ (d-1) p
    change d-1 < 8*B*c at x
    omega
  have mul_le : 8*B*((μ+1)*h) ≤ localDenom B μ*h := by
    unfold localDenom
    have z : μ+1 ≤ 2*μ := by omega
    have a := Nat.mul_le_mul_left (8*B) (Nat.mul_le_mul_right h z)
    have b := Nat.mul_le_mul_right (B*μ*h) (show 16 ≤ 100 by decide)
    nlinarith only [a,b]
  have lt_ : (μ+1)*h<c := Nat.lt_of_mul_lt_mul_left (mul_le.trans_lt (hlo.trans_le chi))
  exact (forbiddenSmall_dyadic d h μ cap).trans_lt (Nat.pow_lt_pow_right (by decide) lt_)

theorem manuscript_local_search_complete (d B μ : ℕ) (dp : 0<d) (bp : 0<B)
    (mp : 0<μ) (cap : d≤2^μ) :
    ∃ rank, searchRank (localCount d B) d (localCut d B μ) = some rank :=
  searchRank_complete _ _ _ dp (manuscript_local_budget d B μ dp bp mp cap)

#print axioms forbiddenSmall_volume
#print axioms forbiddenSmall_dyadic
#print axioms manuscript_local_budget
#print axioms manuscript_local_search_complete
end ETHSharpOuter.BinaryLocal
