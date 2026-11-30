import Paper7.AlgebraPermissionTransferCramer

/-! Magnitudes of the public denominator and *each* public
numerator in the interpolation at the identity. -/
namespace Paper7.PermissionTransferCoefficientHeight
open Finset Matrix PermissionTransferRank PermissionTransferCramer
open scoped BigOperators Classical Matrix
attribute [local instance] Classical.propDecidable

def inputBits (h:ℕ):ℕ:=PermissionTransferHeight.bits h*h
noncomputable def gramBits (h:ℕ):ℕ:=Nat.clog 2 (Fintype.card (Sample h))+2*inputBits h
noncomputable def detBits (h:ℕ):ℕ:=Fintype.card (Col h)*(gramBits h+Nat.clog 2 (Fintype.card (Col h)))
noncomputable def numBits (h:ℕ):ℕ:=Nat.clog 2 (Fintype.card (Col h))+inputBits h+detBits h

theorem rows {h:ℕ} (s:Sample h) (j:Col h):|A h s j|≤(2:ℤ)^inputBits h:=
  by
    unfold A inputBits PermissionTransferResponse.integer
    rw [←PermissionClausePath.grid]
    exact PermissionTransferHeight.entries _ (PermissionTransferHeight.matrix s) _

theorem idRow {h:ℕ} (j:Col h):|v h j|≤1:=by
  change |∏i:Fin 4,PermissionTransferGrid.flat (1:Matrix Bool Bool ℤ) i^expn j i|≤1
  rw [abs_prod];simp_rw [abs_pow]
  apply (prod_le_prod (g:=fun _=>(1:ℤ)) (fun _ _=>by positivity) (fun i _=>?_)).trans_eq (by simp)
  unfold PermissionTransferGrid.flat
  apply pow_le_one₀ (abs_nonneg _)
  rw [Matrix.one_apply];split <;> norm_num

theorem sumHeight {I:Type} [Fintype I] (a:I→ℤ) (ha:∀i,|a i|≤(2:ℤ)^b):
    |∑i:I,a i|≤(2:ℤ)^(Nat.clog 2 (Fintype.card I)+b):=by
  have count:(Fintype.card I:ℤ)≤(2:ℤ)^Nat.clog 2 (Fintype.card I):=by
    exact_mod_cast Nat.le_pow_clog (by decide:1<2) (Fintype.card I)
  rw [pow_add]
  calc _≤∑i:I,|a i|:=abs_sum_le_sum_abs .. 
       _≤∑_i:I,(2:ℤ)^b:=sum_le_sum (fun i _=>ha i)
       _=(Fintype.card I:ℤ)*2^b:=by simp
       _≤_:=mul_le_mul_of_nonneg_right count (by positivity)

theorem gramEntry {h:ℕ} (i j:Col h):|gram h i j|≤(2:ℤ)^gramBits h:=by
  apply sumHeight
  intro s;rw [abs_mul,show 2*inputBits h=inputBits h+inputBits h by omega,pow_add]
  exact mul_le_mul (rows s i) (rows s j) (abs_nonneg _) (by positivity)

theorem replaceEntry {h:ℕ} (c i j:Col h):|(gram h).updateCol c (v h) i j|≤(2:ℤ)^gramBits h:=by
  by_cases eq:j=c
  · subst j;rw [Matrix.updateCol_self];exact (idRow i).trans (one_le_pow₀ (by norm_num))
  · rw [Matrix.updateCol_ne eq];exact gramEntry i j

theorem denominator (h:ℕ):|den h|≤(2:ℤ)^detBits h:=PermissionTransferHeight.minor _ _ gramEntry

theorem cramerEntry {h:ℕ} (c:Col h):|(gram h).cramer (v h) c|≤(2:ℤ)^detBits h:=by
  rw [Matrix.cramer_apply];exact PermissionTransferHeight.minor _ _ (replaceEntry c)

theorem numerator {h:ℕ} (s:Sample h):|num h s|≤(2:ℤ)^numBits h:=by
  rw [numBits,add_assoc];apply sumHeight
  intro c;rw [abs_mul,pow_add]
  exact mul_le_mul (rows s c) (cramerEntry c) (abs_nonneg _) (by positivity)

#print axioms gramEntry
#print axioms denominator
#print axioms numerator
end Paper7.PermissionTransferCoefficientHeight
