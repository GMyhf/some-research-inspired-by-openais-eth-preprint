import Paper7.AlgebraPermissionPeakCapacity
import Paper7.AlgebraPermissionMixedPrinted

/-! From heterogeneous physical budgets to a peak among the actual listed
quotients, including the middle-layer loss of the decision minor. -/
namespace Paper7.PermissionPeakBudget
open Finset PermissionPeakCapacity
open scoped Classical BigOperators
variable {J:Type} [Fintype J]

noncomputable def pool (L:J→List ℕ):Finset ℕ:=univ.biUnion (fun j=>(L j).toFinset)
noncomputable def peak (L:J→List ℕ):ℕ:=if h:(pool L).Nonempty then (pool L).max' h else 0

theorem cap (L:J→List ℕ) (j:J) (a:ℕ) (ha:a∈L j):a≤peak L:=by
  have mem:a∈pool L:=mem_biUnion.mpr ⟨j,mem_univ _,List.mem_toFinset.mpr ha⟩
  rw [peak,dif_pos ⟨_,mem⟩];exact le_max' _ _ mem

theorem attained (L:J→List ℕ) (pos:0<peak L):∃j,∃a∈L j,a=peak L:=by
  by_cases h:(pool L).Nonempty
  · have hmem:peak L∈pool L:=by rw [peak,dif_pos h];exact max'_mem ..
    obtain ⟨j,_,ha⟩:=mem_biUnion.mp hmem
    exact ⟨j,_,List.mem_toFinset.mp ha,rfl⟩
  · simp [peak,h] at pos

theorem middle (k:ℕ):1/(k+1:ℚ)≤(k.choose (k/2):ℚ)/2^k:=by
  have h:(2:ℚ)^k≤(k+1)*(k.choose (k/2):ℚ):=by exact_mod_cast DecisionMinor.middle k
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr;simpa [mul_comm] using h

theorem total (n m:J→ℕ) (k g:ℕ) (gaps:∀j,g≤m j) (price:1/(k+1:ℚ)≤∑j,(n j:ℚ)/(2:ℚ)^m j):
    2^g≤(k+1)*∑j,n j:=by
  have capped:(∑j,(n j:ℚ)/(2:ℚ)^m j)≤(∑j,(n j:ℚ))/(2:ℚ)^g:=by
    rw [sum_div];apply sum_le_sum;intro j _
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) (gaps j))
  have h:=(div_le_div_iff₀ (by positivity) (by positivity)).mp (price.trans capped)
  rw [one_mul,mul_comm] at h
  exact_mod_cast h

theorem logarithm (n m:J→ℕ) (h:J→ℕ) (L:J→List ℕ) (k g u B H D β F:ℕ)
    (gaps:∀j,g≤m j) (price:1/(k+1:ℚ)≤∑j,(n j:ℚ)/(2:ℚ)^m j)
    (poly:(k+1)*Fintype.card J≤2^(F*u)) (coords:∀j,h j≤H*u^β)
    (model:∀j,n j≤2^(h j*exponent B D (Nat.log 2 (peak L+1)))):
    g≤F*u+(H*u^β)*exponent B D (Nat.log 2 (peak L+1)):=by
  let E:=exponent B D (Nat.log 2 (peak L+1))
  have all_ (j):n j≤2^((H*u^β)*E):=(model j).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right E (coords j)))
  have sum_: (∑j,n j)≤Fintype.card J*2^((H*u^β)*E):=by
    simpa using (sum_le_sum (s:=univ) (fun j _=>all_ j))
  apply (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
  rw [pow_add]
  exact (total n m k g gaps price).trans ((Nat.mul_le_mul_left (k+1) sum_).trans ((Nat.mul_assoc ..) ▸ Nat.mul_le_mul_right _ poly))

/-- Both the ordinary full-box and sparse-product records obey the same
numerical estimate. A correlated thin Smith capacity needs its own bound. -/
inductive Model (n h p:ℕ) (L:List ℕ) (B:ℕ):Prop
  | full (sz:Fin h→ℕ) (hp:0<p) (bound_:n≤Fintype.card (ReceiverCells.Feature sz (FinitePrecision.depthOfSchedule L) p)):Model n h p L B
  | sparse (q:ℕ) (qs:q≤2^B) (bound_:n≤SparseProductFeatures.Amount h q p L):Model n h p L B

theorem model_bound (n h p D B:ℕ) (L:List ℕ) (A:ℕ) (model:Model n h p L B)
    (hs:h≤2^B) (ps:p≤2^B) (d:L.length≤D) (caps:∀a∈L,a≤A):n≤2^(h*exponent B D (Nat.log 2 (A+1))):=by
  cases model with
  | full sz hp bound_=>exact bound_.trans (PermissionPeakCapacity.full sz L hp hs ps d caps)
  | sparse q qs bound_=>exact bound_.trans (PermissionPeakCapacity.sparse L d hs qs ps caps)

#print axioms total
#print axioms logarithm
#print axioms model_bound
end Paper7.PermissionPeakBudget
