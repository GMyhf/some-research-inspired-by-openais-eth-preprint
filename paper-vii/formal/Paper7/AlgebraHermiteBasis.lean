import Paper7.AlgebraTaperedOrigin

/-! Explicit scaled Hermite basis, including its exact truncated
reciprocal. Its origin row is the same linear functional as the CRT
construction, so the valuation proof can use the printed coefficients. -/

namespace Paper7.NativeBasis

open Polynomial Finset HermiteJetTransport
open scoped Polynomial BigOperators

variable {I : Type} [Fintype I] [DecidableEq I] (x:I→ℚ) (hx:Function.Injective x) (n:I→ℕ)

noncomputable def factor (i q:I) := C ((x i-x q)⁻¹)*(X-C (x q))
noncomputable def mask (i:I) := ∏q∈univ.erase i,(factor x i q)^(n q)
noncomputable def forward (i:I) (α:ℚ) := C (x i)+C α*X
noncomputable def backward (i:I) (α:ℚ) := C α⁻¹*(X-C (x i))
noncomputable def reciprocal {R:Type} [CommRing R] (P:R[X]) (k:ℕ) := ∑j∈range k,(1-P)^j
noncomputable def cut {R:Type} [CommRing R] (k:ℕ) (P:R[X]) := P %ₘ (X^k)
noncomputable def localPiece (i:I) (α:ℚ) (j:ℕ) :=
  cut (n i) (X^j*reciprocal ((mask x n i).comp (forward x i α)) (n i))
noncomputable def basis (i:I) (α:ℚ) (j:ℕ) := mask x n i*(localPiece x n i α j).comp (backward x i α)

include hx in
theorem mask_at (i:I) : (mask x n i).eval (x i)=1 := by
  rw [mask,eval_prod];apply prod_eq_one;intro q hq
  have nz : x i-x q≠0 := sub_ne_zero.mpr (fun e=>(mem_erase.mp hq).1 (hx e).symm)
  simp only [eval_pow,factor,eval_mul,eval_C,eval_sub,eval_X,inv_mul_cancel₀ nz,one_pow]

theorem other_jet (i q:I) (h:q≠i) : jet (x q) (n q) (mask x n i)=0 := by
  apply (jet_zero_iff ..).mpr
  apply dvd_trans _ (dvd_prod_of_mem (fun j=>(factor x i j)^(n j)) (mem_erase.mpr ⟨h,mem_univ q⟩))
  change (X-C (x q))^(n q)∣(C ((x i-x q)⁻¹)*(X-C (x q)))^(n q)
  rw [mul_pow];exact dvd_mul_left .. 

omit [Fintype I] [DecidableEq I] in
theorem inverse_comp (i:I) {α:ℚ} (ha:α≠0) : (forward x i α).comp (backward x i α)=X := by
  rw [forward,add_comp,C_comp,mul_comp,C_comp,X_comp,backward,←mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
  ring

theorem reciprocal_identity {R:Type} [CommRing R] (P:R[X]) (k:ℕ) :
    P*reciprocal P k=1-(1-P)^k := by
  induction k with
  | zero => simp [reciprocal]
  | succ k ih =>
    rw [reciprocal,sum_range_succ,mul_add,←reciprocal,ih,pow_succ];ring

include hx in
theorem self_jet (i:I) (α:ℚ) (ha:α≠0) (j:ℕ) :
    jet (x i) (n i) (basis x n i α j)=jet (x i) (n i) ((backward x i α)^j) := by
  let E:=mask x n i
  let A:=forward x i α
  let B:=backward x i α
  let φ:=jet (x i) (n i)
  have nil : φ (B^(n i))=0 := (jet_zero_iff ..).mpr (by
    change (X-C (x i))^(n i)∣(C α⁻¹*(X-C (x i)))^(n i)
    rw [mul_pow];exact dvd_mul_left ..)
  have trunc (P:ℚ[X]) : φ ((cut (n i) P).comp B)=φ (P.comp B) := by
    rw [cut,modByMonic_eq_sub_mul_div _ ((monic_X).pow _),sub_comp,mul_comp,pow_comp,X_comp,map_sub,map_mul,nil,zero_mul,sub_zero]
  have at0 : (1-E).eval (x i)=0 := by
    rw [eval_sub,eval_one,mask_at x hx n];simp
  have ds : φ ((1-E)^(n i))=0 := (jet_zero_iff ..).mpr (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr at0) (n i))
  have identity := congrArg (fun P:ℚ[X]=>φ (P.comp B)) (reciprocal_identity (E.comp A) (n i))
  simp only [mul_comp,sub_comp,one_comp,pow_comp,comp_assoc,show A.comp B=X from inverse_comp x i ha,
    comp_X,map_mul,map_sub,map_one,ds,sub_zero] at identity
  change φ (E*((cut (n i) (X^j*reciprocal (E.comp A) (n i))).comp B))=φ (B^j)
  rw [map_mul,trunc,mul_comp,pow_comp,X_comp,map_mul,mul_left_comm,identity,mul_one]

theorem degree_bound (i:I) (α:ℚ) (j:Fin (n i)) : (basis x n i α j.val).degree<↑(∑q,n q) := by
  have A : (mask x n i).natDegree≤∑q∈univ.erase i,n q := by
    apply (natDegree_prod_le ..).trans (sum_le_sum _)
    intro q _
    apply (natDegree_pow_le ..).trans
    have one : (factor x i q).natDegree≤1 := (natDegree_C_mul_le ..).trans (natDegree_X_sub_C_le _)
    nlinarith
  have dp := degree_modByMonic_lt (X^j.val*reciprocal ((mask x n i).comp (forward x i α)) (n i)) ((monic_X (R:=ℚ)).pow (n i))
  rw [degree_X_pow] at dp
  have dn : (localPiece x n i α j.val).natDegree<n i := by
    by_cases hz:localPiece x n i α j.val=0
    · rw [hz,natDegree_zero];exact Nat.zero_lt_of_lt j.isLt
    · exact (natDegree_lt_iff_degree_lt hz).mpr dp
  have B : (backward x i α).natDegree≤1 := (natDegree_C_mul_le ..).trans (natDegree_X_sub_C_le _)
  have within := (natDegree_comp_le (p:=localPiece x n i α j.val) (q:=backward x i α)).trans (Nat.mul_le_mul_left _ B)
  rw [Nat.mul_one] at within
  have total:=add_sum_erase univ n (mem_univ i)
  have lt : (basis x n i α j.val).natDegree<∑q,n q := by
    apply (natDegree_mul_le ..).trans_lt
    omega
  exact (basis x n i α j.val).degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr lt)

theorem origin_weight (i:I) (α:ℚ) (ha:α≠0) (j:Fin (n i)) :
    NativeHermite.weight x hx n i j/α^j.val=(basis x n i α j.val).eval 0 := by
  let Q := basis x n i α j.val
  let v : degreeLT ℚ (∑q,n q) := ⟨Q,mem_degreeLT.mpr (degree_bound x n i α j)⟩
  let z := jet (x i) (n i) ((backward x i α)^j.val)
  have equiv : (hermiteEquiv x hx n) v = LinearMap.single ℚ _ i z := by
    funext q;change jet (x q) (n q) Q=_
    by_cases h:q=i
    · subst q;simpa only [LinearMap.single_apply,Pi.single_eq_same] using self_jet x hx n i α ha j.val
    · rw [LinearMap.single_apply,Pi.single_eq_of_ne h]
      change jet (x q) (n q) (mask x n i*_)=0
      rw [map_mul,other_jet x n i q h,zero_mul]
  have inv := (hermiteEquiv x hx n).symm_apply_eq.mpr equiv.symm
  have use : NativeHermite.localRow x hx n i z=Q.eval 0 :=
    (congrArg (fun f:degreeLT ℚ (∑q,n q)=>f.val.coeff 0) inv).trans (coeff_zero_eq_eval_zero Q)
  have zz : z=(α⁻¹)^j.val • jet (x i) (n i) ((X-C (x i))^j.val) := by
    change jet (x i) (n i) ((C α⁻¹*(X-C (x i)))^j.val)=_
    rw [mul_pow,←map_pow,←smul_eq_C_mul]
    exact (Ideal.Quotient.mkₐ ℚ (nodeIdeal (x i) (n i))).toLinearMap.map_smul _ _
  rw [zz,map_smul,smul_eq_mul] at use
  simpa only [NativeHermite.weight,div_eq_mul_inv,inv_pow,mul_comm] using use

#print axioms mask_at
#print axioms self_jet
#print axioms degree_bound
#print axioms origin_weight

end Paper7.NativeBasis
