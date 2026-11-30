import Paper7.NativeModeEulerBound

/-! Count every positive-weight address, including addresses whose
coefficient vanishes. The estimate is uniform in the number of
listed weights and colors. -/
noncomputable section
namespace Paper7.NativeModeCount
open Real Finset
open scoped BigOperators

abbrev Rect (C L p:ℕ):=Fin C→Fin L→Fin (p+1)
def weight {C L p:ℕ} (β:Rect C L p):ℕ:=∑c,∑j,(j.val+1)*(β c j).val
abbrev Menu (C L p:ℕ):={β:Rect C L p // weight β≤p}

theorem partition (b:ℝ) (C L p:ℕ):
    (∑β:Rect C L p,Real.exp (-b*(weight β:ℝ)))=
      (∏j:Fin L,∑u:Fin (p+1),(Real.exp (-b*(j.val+1)))^u.val)^C:=by
  classical
  have each (β:Rect C L p):Real.exp (-b*(weight β:ℝ))=
      ∏c,∏j,(Real.exp (-b*(j.val+1)))^(β c j).val:=by
    rw [weight];push_cast;simp only [Finset.mul_sum,Real.exp_sum,←Real.exp_nat_mul]
    apply Finset.prod_congr rfl;intro c _;apply Finset.prod_congr rfl;intro j _;congr 1;ring
  simp only [each]
  rw [←Fintype.prod_sum (f:=fun (_:Fin C) (g:Fin L→Fin (p+1))=>∏j:Fin L,(Real.exp (-b*(j.val+1)))^(g j).val)]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [Fintype.prod_sum (fun (j:Fin L) (u:Fin (p+1))=>(Real.exp (-b*(j.val+1)))^u.val)]

theorem cutoff_le (b:ℝ) (pos:0<b) (C L p:ℕ):
    (Fintype.card (Menu C L p):ℝ)*Real.exp (-b*p)≤∑β:Rect C L p,Real.exp (-b*(weight β:ℝ)):=by
  classical
  let f (v:Rect C L p):ℝ:=Real.exp (-b*(weight v:ℝ))
  calc
    _=∑_:Menu C L p,Real.exp (-b*p):=by simp
    _≤∑v:Menu C L p,f v.val:=by
      apply Finset.sum_le_sum;intro v _;apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr pos.le);exact_mod_cast v.property
    _≤∑v:Rect C L p,f v:=by
      rw [←Fintype.sum_subtype_add_sum_subtype (fun β:Rect C L p=>weight β≤p) f]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _=>(Real.exp_pos _).le))

theorem column_bound (b:ℝ) (pos:0<b) (L p:ℕ):
    (∏j:Fin L,∑u:Fin (p+1),(Real.exp (-b*(j.val+1)))^u.val)≤Real.exp (2/b):=by
  let q (j:ℕ):ℝ:=Real.exp (-b*(j+1))
  have q0(j:ℕ):0<q j:=Real.exp_pos _
  have qs(j:ℕ):q j<1:=Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pos) (by positivity))
  apply le_trans (b:=(∏j:Fin L,Real.exp (-Real.log (1-q j.val))))
  · apply Finset.prod_le_prod (fun j _=>Finset.sum_nonneg (fun _ _=>pow_nonneg (q0 j.val).le _))
    intro j _
    have hs:=hasSum_geometric_of_lt_one (q0 j.val).le (qs j.val)
    rw [Real.exp_neg,Real.exp_log (sub_pos.mpr (qs _)),Fin.sum_univ_eq_sum_range]
    exact (hs.summable.sum_le_tsum (range (p+1)) (fun _ _=>pow_nonneg (q0 j.val).le _)).trans_eq hs.tsum_eq
  · rw [←Real.exp_sum];apply Real.exp_le_exp.mpr
    exact (Fin.sum_univ_eq_sum_range (fun j:ℕ=> -Real.log (1-q j)) L).trans_le (log_product b pos L)

theorem full_count (b:ℝ) (pos:0<b) (C L p:ℕ):
    (Fintype.card (Menu C L p):ℝ)≤Real.exp (b*p+2*C/b):=by
  have lim:=cutoff_le b pos C L p;rw [partition] at lim
  have main: (Fintype.card (Menu C L p):ℝ)*Real.exp (-b*p)≤(Real.exp (2/b))^C:=
    lim.trans (pow_le_pow_left₀ (Finset.prod_nonneg (fun j _=>Finset.sum_nonneg (fun u _=>pow_nonneg (Real.exp_pos _).le _))) (column_bound b pos L p) C)
  rw [←Real.exp_nat_mul] at main
  have expn:Real.exp (-b*p)*Real.exp (b*p)=1:=by rw [←Real.exp_add,show -b*(p:ℝ)+b*p=0 by ring,Real.exp_zero]
  calc
    _=(((Fintype.card (Menu C L p):ℝ)*Real.exp (-b*p))*Real.exp (b*p)):=by rw [mul_assoc,expn,mul_one]
    _≤Real.exp ((C:ℝ)*(2/b))*Real.exp (b*p):=mul_le_mul_of_nonneg_right main (Real.exp_pos _).le
    _=Real.exp (b*p+2*C/b):=by rw [←Real.exp_add];congr 1;ring

end Paper7.NativeModeCount
#print axioms Paper7.NativeModeCount.full_count
