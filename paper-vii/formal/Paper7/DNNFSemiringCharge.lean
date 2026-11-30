import Paper7.DNNFSemiringMenus

/-! At uniform per-candidate gate/leaf caps the concrete union bound
charges log menu cardinality, log gate count and the full leaf width. -/

noncomputable section
namespace Paper7.DNNF.Positive
open scoped BigOperators
variable {J:Type} [Fintype J]

theorem common_budget (s w:J→ℕ) (G b:ℕ) (g:∀j,s j≤G) (width:∀j,w j≤b) :
    3*(1+∑j,(s j*cap (w j)+s j+1))+1≤25*(Fintype.card J+1)*(G+1)*2^b := by
  let L := (G+1)*2^b
  have two := Nat.one_le_two_pow (n := b)
  have one (j:J) : s j*cap (w j)+s j+1≤8*L := by
    have pow := Nat.pow_le_pow_right (by decide : 0<2) (width j)
    have bound := Nat.mul_le_mul (g j) (Nat.mul_le_mul_left 6 pow)
    change s j*(6*2^(w j))+s j+1≤8*((G+1)*2^b)
    nlinarith only [bound,g j,two,Nat.mul_le_mul_left G two]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => one j)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  dsimp only [L] at sum
  nlinarith only [sum,two,Nat.mul_le_mul_left G two]

theorem logarithmic_charge (R W:J→Type) [∀j,CommSemiring (R j)] [∀j,DecidableEq (W j)]
    (m:ℕ) (hm:0<m) (s w:J→ℕ) (P:∀j,Program (Fin (Counterexample.n m)⊕W j) (R j) (s j))
    (small:∀j i,((P j).node i).leafWidth≤w j) (nc:∀j,Noncancelling (R j)) (sep:∀j,(P j).Separate)
    (cover:∀x,(∃j,∃y:W j→Bool,(P j).val (Sum.elim x y) (P j).root≠0) ↔
      PinnedCNF.modelCount (Counterexample.formula m hm x)=1)
    (G b:ℕ) (g:∀j,s j≤G) (width:∀j,w j≤b) :
    (m:ℝ)*Real.log Counterexample.base≤Real.log 25 + Real.log ((Fintype.card J:ℝ)+1)+Real.log ((G:ℝ)+1)+(b:ℝ)*Real.log 2 := by
  have lower := family_charge R W m hm s w P small nc sep cover
  have upper : 3*((1+∑j,(s j*cap (w j)+s j+1):ℕ):ℝ)+1≤25*((Fintype.card J:ℝ)+1)*(G+1)*2^b := by
    exact_mod_cast common_budget s w G b g width
  have logs := Real.log_le_log (pow_pos (lt_trans zero_lt_one Counterexample.base_gt) m) (lower.trans upper)
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_pow] at logs
  exact logs

end Paper7.DNNF.Positive

#print axioms Paper7.DNNF.Positive.logarithmic_charge
