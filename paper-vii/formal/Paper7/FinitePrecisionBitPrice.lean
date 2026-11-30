import Paper7.FinitePrecisionPriceRestriction

/-! Sharp two-site geometric price for the original readout frontier;
the attaining binary tensor is the actual universal integer word table. -/

namespace Paper7.TwoSitePrice
open MaskRank
open scoped Matrix
variable {r P j:ℕ} (s:Fin r→ℕ) (hj:j<P)
variable {X Y:Type} [Fintype X] [Fintype Y]
variable (A:Matrix X (Fin r) (ZMod (2^P))) (B:Matrix (Fin r) Y (ZMod (2^P)))
variable {L:ℝ} (S:Laws F₂ L)

noncomputable def gamma:ℕ:=(compress (P:=P) s (2^j)).rank
abbrev observed:Matrix X Y F₂ :=(A*Matrix.diagonal (fun i=>(2:ZMod (2^P))^s i)*B).map (wordBit j)
abbrev witness:= (GeometricBudget.universal (fun i=>(2:ZMod (2^P))^s i)).map (wordBit j)

include hj in
theorem extremal (hL:0≤L) (hn:observed (j:=j) s A B≠0) :
    S.value (observed (j:=j) s A B)≤((L*Real.logb 2 (gamma (P:=P) (j:=j) s):ℝ):WithBot ℝ) := by
  have hr:0<(observed (j:=j) s A B).rank:=Nat.pos_of_ne_zero (fun z=>hn ((zero_iff _).mp z))
  have leq:(observed (j:=j) s A B).rank≤gamma (P:=P) (j:=j) s:=extremal_bound s hj A B
  rw [normalized S _ hr,WithBot.coe_le_coe]
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hr)
    (by exact_mod_cast leq)) hL

include hj in
theorem attained (hg:0<gamma (P:=P) (j:=j) s) :
    S.value (witness (P:=P) (j:=j) s)=((L*Real.logb 2 (gamma (P:=P) (j:=j) s):ℝ):WithBot ℝ) := by
  have hr:(witness (P:=P) (j:=j) s).rank=gamma (P:=P) (j:=j) s:=attained_rank s hj
  rw [normalized S _ (hr.symm ▸ hg),hr]

include hj in
theorem vanishes (hg:gamma (P:=P) (j:=j) s=0) :
    observed (j:=j) s A B=0 ∧ S.value (observed (j:=j) s A B)=⊥ := by
  have h: (observed (j:=j) s A B).rank≤gamma (P:=P) (j:=j) s:=extremal_bound s hj A B
  rw [hg] at h
  have hz:=(zero_iff _).mp (Nat.eq_zero_of_le_zero h)
  exact ⟨hz,hz ▸ S.zero⟩

#print axioms extremal
#print axioms attained
#print axioms vanishes
end Paper7.TwoSitePrice
