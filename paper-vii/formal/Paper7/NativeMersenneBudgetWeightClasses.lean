import Paper7.NativeMersenneBudgetSchedules

/-! Each positive root weight has exactly two genuine mode variables
per crossed packet, including vacant tiles. The rescaled integer depth
is compared directly to the logarithm of the real degree ratio. -/
noncomputable section
namespace Paper7.NativeMersenne.Budget
open NativeModeCount ModeLabels NativePhysicalSlots.Packing
open scoped BigOperators

theorem crossed_tile (S:Symbols B G) (p:Fin B) (r:Tile d):
    src S p r≠dst S p r ↔ S p false≠S p true:=by
  unfold src dst;cases h:digit d r.val
  · rfl
  · exact ne_comm

def colors (S:Symbols B G):Color S d≃Picked S×Tile d where
  toFun z:=(⟨z.2.1,(crossed_tile S z.2.1 z.2.2.val).mp (fun eq=>z.2.2.property.1 (eq.trans z.2.2.property.2))⟩,z.2.2.val)
  invFun z:=⟨dst S z.1.val z.2,z.1.val,z.2,(crossed_tile S z.1.val z.2).mpr z.1.property,rfl⟩
  left_inv z:=by
    rcases z with ⟨g,p,⟨r,ne,h⟩⟩;subst g;rfl
  right_inv _:=rfl

theorem each_weight (tag:Fin M→Class a) (d:Fin a) (n:ℕ) (j:Fin n):
    let S:=labelAt tag d
    let Variables:=(g:Fin 64)×(p:Fin (packets tag))×Target S p g 0 n
    64*Fintype.card {z:Variables//z.2.2.2=j}=126*packets tag:=by
  let S:=labelAt tag d
  let C:=Color S 0;let Variables:=(g:Fin 64)×(p:Fin (packets tag))×Target S p g 0 n
  let single:{z:Variables//z.2.2.2=j}≃C:=
    {toFun:=fun z=>⟨z.val.1,z.val.2.1,z.val.2.2.1⟩,
     invFun:=fun z=>⟨⟨z.1,z.2.1,z.2.2,j⟩,rfl⟩,
     left_inv:=by rintro ⟨⟨g,p,r,b⟩,rfl⟩;rfl,
     right_inv:=fun _=>rfl}
  change 64*Fintype.card {z:Variables//z.2.2.2=j}=_
  rw [Fintype.card_congr single,Fintype.card_congr (colors S),Fintype.card_prod,Fintype.card_fin]
  have h:= (geometry tag d).1
  change 64*Fintype.card (Picked S)=63*packets tag at h
  change 64*(Fintype.card (Picked S)*2)=_;omega

theorem ratio_logarithm (M δ:ℕ) (dp:0<δ) (large:4≤ratio M δ):
    (131072:ℝ)*ratio M δ≤Real.logb 2 ((M:ℝ)/δ) ∧
    Real.logb 2 ((M:ℝ)/δ)≤262144*ratio M δ:=by
  let R:=M/δ;let L:=R.log2;let u:=ratio M δ
  have li:4≤L/131072:=large
  have u_:(131072:ℕ)*u≤L:=Nat.mul_div_le _ _
  have hi:L+2≤262144*u:=by change L+2≤262144*(L/131072);omega
  have rp:0<R:=by
    by_contra no
    have z:R=0:=Nat.eq_zero_of_not_pos no
    change 4≤R.log2/131072 at li
    rw [z] at li
    exact (by decide:¬4≤(0:ℕ).log2/131072) li
  have p:2^L≤R:=Nat.log2_self_le rp.ne'
  have m:R*δ≤M:=Nat.div_mul_le_self M δ
  have den:(0:ℝ)<δ:=by exact_mod_cast dp
  have bar:(R:ℝ)≤(M:ℝ)/δ:=(le_div_iff₀ den).mpr (by exact_mod_cast m)
  have positive:(0:ℝ)<(M:ℝ)/δ:=lt_of_lt_of_le (by exact_mod_cast rp) bar
  have power:(2:ℝ)^L≤(M:ℝ)/δ:=(show (2:ℝ)^L≤R by exact_mod_cast p).trans bar
  have low:=Real.logb_le_logb_of_le (b:=(2:ℝ)) (by norm_num) (by positivity) power
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num:1<(2:ℝ)),mul_one] at low
  have fraction:=Real.logb_le_logb_of_le (b:=(2:ℝ)) (by norm_num) positive (show (M:ℝ)/δ≤2+(M:ℝ)/δ by linarith)
  have upper:=NativeDfsActive.Rate.floor_log M δ dp
  exact ⟨(show (131072:ℝ)*u≤L by exact_mod_cast u_).trans low,
    (fraction.trans upper).trans (by change (L:ℝ)+2≤262144*u;exact_mod_cast hi)⟩

end Paper7.NativeMersenne.Budget
#print axioms Paper7.NativeMersenne.Budget.each_weight
#print axioms Paper7.NativeMersenne.Budget.ratio_logarithm
