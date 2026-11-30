import Paper7.AlgebraFourierGroup
import Paper7.AlgebraFourierMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Perfectness of the actual mixed-power pairing, with normalization
and phase shift matched to the most significant output digit. -/

namespace Paper7.FourierGroup

open scoped BigOperators ComplexConjugate Real

noncomputable def matrix {r : ℕ} {l : Fin r→ℕ} (u v : Group l) : ℂ :=
  ∏i,ZMod.stdAddChar (v i*u i)

private theorem char_conj {l : ℕ} (v : Word l) : conj (ZMod.stdAddChar v)=ZMod.stdAddChar (-v) := by
  rw [AddChar.map_neg_eq_inv]
  exact (Complex.inv_eq_conj (Circle.norm_coe (ZMod.toCircle v))).symm

theorem orthogonal {r : ℕ} {l : Fin r→ℕ} (u z : Group l) :
    ∑v,matrix u v*conj (matrix z v)=if u=z then (Fintype.card (Group l):ℂ) else 0 := by
  classical
  have he (v : Group l) : matrix u v*conj (matrix z v)=∏i,ZMod.stdAddChar (v i*(u i-z i)) := by
    dsimp only [matrix]; rw [map_prod,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _
    rw [char_conj,←AddChar.map_add_eq_mul]
    congr 1; ring
  simp_rw [he]
  rw [←Fintype.prod_sum (fun i (v : Word (l i)) => ZMod.stdAddChar (v*(u i-z i)))]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
  split_ifs with h
  · subst z
    simp [Group,Fintype.card_pi]
  · obtain ⟨i,hi⟩ : ∃i,u i≠z i := by
      by_contra! hh; exact h (funext hh)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sub_ne_zero.mpr hi])

private theorem char_nat (l a : ℕ) : ZMod.stdAddChar (a:Word l)=
    Complex.exp (2*π*Complex.I*(a:ℂ)/(2^l:ℕ)) := by
  simpa using ZMod.stdAddChar_coe (N:=2^l) (a:ℤ)

theorem char_scale {K l : ℕ} (h : l≤K) (a : Word l) :
    ZMod.stdAddChar (scale h a)=ZMod.stdAddChar a := by
  rw [←ZMod.natCast_zmod_val a,scale_nat]
  have e : (2:Word K)^(K-l)*(a.val:Word K)=((2^(K-l)*a.val:ℕ):Word K) := by push_cast; rfl
  rw [e,char_nat,char_nat]
  congr 1
  push_cast
  rw [show (2:ℂ)^K=2^(K-l)*2^l by rw [←pow_add,Nat.sub_add_cancel h]]
  field_simp

private theorem char_sum {I : Type*} (K : ℕ) (a : I→Word K) (S : Finset I) :
    ZMod.stdAddChar (∑i∈S,a i)=∏i∈S,ZMod.stdAddChar (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert i S hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,AddChar.map_add_eq_mul,ih]

theorem char_phase {r K : ℕ} {l : Fin r→ℕ} (h : ∀i,l i≤K) (u v : Group l) :
    ZMod.stdAddChar (phase h u v)=matrix u v := by
  change ZMod.stdAddChar (∑i,scale (h i) (v i*u i))=_
  rw [char_sum]; simp only [char_scale,matrix]

noncomputable def rotation (j : ℕ) : ℂ := Complex.exp ((FourierSine.step (2^j):ℂ)*Complex.I)

theorem rotated (j : ℕ) (p : Word (j+1)) :
    ((rotation j)*ZMod.stdAddChar p).im=FourierSine.sample (2^j) p.val := by
  rw [show ZMod.stdAddChar p=ZMod.stdAddChar (p.val:Word (j+1)) by rw [ZMod.natCast_zmod_val],char_nat]
  dsimp only [rotation,FourierSine.sample]
  rw [←Complex.exp_add,←Complex.exp_ofReal_mul_I_im]
  congr 2
  dsimp [FourierSine.step]
  push_cast
  rw [pow_succ (2:ℂ) j]
  field_simp; ring

theorem real_rectangle {r j : ℕ} {l : Fin r→ℕ} (h : ∀i,l i≤j+1)
    (b : Group l→Bool) (A B : Finset (Group l)) :
    |FourierProtocol.corr (fun u v => FourierSine.sample (2^j) (phase h u v).val) (fun _ => b) A B|≤
      Real.sqrt ((Fintype.card (Group l):ℝ)*A.card*B.card) := by
  have he (u v : Group l) := rotated j (phase h u v)
  simp_rw [char_phase] at he
  simp_rw [←he]
  exact FourierMatrix.rectangle matrix orthogonal (rotation j) (Complex.norm_exp_ofReal_mul_I _) b A B

#print axioms orthogonal
#print axioms char_phase
#print axioms rotated
#print axioms real_rectangle

end Paper7.FourierGroup
