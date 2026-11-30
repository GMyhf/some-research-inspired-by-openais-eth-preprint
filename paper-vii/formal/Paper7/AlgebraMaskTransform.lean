import Paper7.AlgebraCanonicalLift
import Paper7.AlgebraDistributedBit
import Mathlib.Data.Finset.Interval
import Mathlib.LinearAlgebra.Matrix.Rank

/-! G3: all binary masks of all actual operand words, their zeta
transform over F₂, and the exact value of that transform on a table. -/

namespace Paper7.MaskRank

open scoped BigOperators Matrix
open DistributedBit

abbrev F₂ := ZMod 2
abbrev Mask (r P : ℕ) := Finset (Fin r×Fin P)

def digits {r P : ℕ} (u : Words r P) : Mask r P :=
  Finset.univ.filter (fun ib => Paper7.CanonicalLift.bits P (u ib.1) ib.2)

def numeric {r P : ℕ} (a : Mask r P) (i : Fin r) :=
  ∑b : Fin P, (if (i,b)∈a then 2^b.val else 0 : ℕ)

theorem numeric_digits {r P : ℕ} (u : Words r P) (i : Fin r) : numeric (digits u) i=(u i).val := by
  simpa only [numeric,digits,Finset.mem_filter,Finset.mem_univ,true_and] using Paper7.CanonicalLift.bits_value P (u i)

noncomputable def digitEquiv (r P : ℕ) : Words r P ≃ Mask r P :=
  Equiv.ofBijective digits ((Fintype.bijective_iff_injective_and_card digits).mpr ⟨by
    intro u v hv; funext i; apply Fin.ext
    simpa only [numeric_digits] using congrArg (fun m => numeric m i) hv,
    by simp [Words,Mask,Fintype.card_finset,←pow_mul,Nat.mul_comm]⟩)

def count {r P : ℕ} (s : Fin r→ℕ) (a b : Mask r P) := ∑i,2^(s i)*numeric a i*numeric b i

def cost {r P : ℕ} (s : Fin r→ℕ) (a : Mask r P) := ∑ ib∈a,2^(s ib.1+ib.2.val)

theorem weighted_sum {r P : ℕ} (s : Fin r→ℕ) (a : Mask r P) (v : Fin r→ℕ) :
    (∑i,2^(s i)*numeric a i*v i)=∑ ib∈a,2^(s ib.1+ib.2.val)*v ib.1 := by
  classical
  have hh : (∑ ib∈a,2^(s ib.1+ib.2.val)*v ib.1) =
      ∑ ib : Fin r × Fin P, if ib∈a then 2^(s ib.1+ib.2.val)*v ib.1 else 0 := by
    simp only [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [hh,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  simp only [numeric,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  by_cases hi : (i,b)∈a <;> simp [hi,pow_add]

theorem cost_eq {r P : ℕ} (s : Fin r→ℕ) (a : Mask r P) : cost s a=∑i,2^(s i)*numeric a i := by
  simpa [cost] using (weighted_sum s a (fun _ => 1)).symm

variable {I : Type*} [Fintype I] [DecidableEq I]

def zeta (I : Type*) [Fintype I] [DecidableEq I] : Matrix (Finset I) (Finset I) F₂ :=
  fun a b => if b⊆a then 1 else 0

theorem zeta_sq : zeta I*zeta I=1 := by
  classical
  ext a b
  have h : (zeta I*zeta I) a b=((Finset.Icc b a).card : F₂) := by
    simp only [Matrix.mul_apply,zeta,ite_mul,one_mul,zero_mul,←ite_and]
    have hh : (Finset.univ.filter (fun i : Finset I => i⊆a ∧ b⊆i)) = Finset.Icc b a := by ext; simp [and_comm]
    rw [←Finset.sum_filter,hh,Finset.sum_const,nsmul_one]
  rw [h,Matrix.one_apply]
  by_cases he : a=b
  · subst b; simp
  · rw [if_neg he]
    by_cases hb : b⊆a
    · have hlt : b.card<a.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hb,Ne.symm he⟩)
      rw [Finset.card_Icc_finset hb,Nat.cast_pow,Nat.cast_ofNat,show (2:F₂)=0 by decide,zero_pow (by omega)]
    · rw [Finset.Icc_eq_empty (fun (h : b≤a) => hb h)]; simp

theorem left_sum {J : Type*} (M : Matrix (Finset I) J F₂) (a : Finset I) (b : J) :
    (zeta I*M) a b=∑x∈a.powerset,M x b := by
  simp only [Matrix.mul_apply,zeta,ite_mul,one_mul,zero_mul,←Finset.sum_filter]
  congr 1
  ext; simp

theorem right_sum {J : Type*} (M : Matrix J (Finset I) F₂) (a : J) (b : Finset I) :
    (M*(zeta I)ᵀ) a b=∑y∈b.powerset,M a y := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,zeta,mul_ite,mul_one,mul_zero,←Finset.sum_filter]
  congr 1
  ext; simp

def transform (M : Matrix (Finset I) (Finset I) F₂) := zeta I*M*(zeta I)ᵀ

theorem transform_formula (M : Matrix (Finset I) (Finset I) F₂) (a b : Finset I) :
    transform M a b=∑x∈a.powerset,∑y∈b.powerset,M x y := by
  rw [transform,right_sum,Finset.sum_comm]; simp only [left_sum]

theorem transform_involutive (M : Matrix (Finset I) (Finset I) F₂) : transform (transform M)=M := by
  have ht : (zeta I)ᵀ*(zeta I)ᵀ=1 := by rw [←Matrix.transpose_mul,zeta_sq,Matrix.transpose_one]
  unfold transform
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,zeta_sq,Matrix.one_mul,Matrix.mul_assoc,ht,Matrix.mul_one]

theorem transform_rank (M : Matrix (Finset I) (Finset I) F₂) : (transform M).rank=M.rank := by
  have h (A : Matrix (Finset I) (Finset I) F₂) : (transform A).rank≤A.rank :=
    (Matrix.rank_mul_le_left (zeta I*A) (zeta I)ᵀ).trans (Matrix.rank_mul_le_right (zeta I) A)
  apply le_antisymm (h M)
  have hh := h (transform M)
  rwa [transform_involutive] at hh

#print axioms digitEquiv
#print axioms weighted_sum
#print axioms zeta_sq
#print axioms transform_rank

end Paper7.MaskRank
