import Paper7.BooleanMultilinear
import Mathlib.Algebra.CharP.Two

/-! Boolean degree for the actual local adaptive witness probes in GB5.
The tree may read a coordinate repeatedly and choose each next coordinate
from its preceding answers.  No fixed support bound is substituted for depth.
-/

namespace Paper7.GlobalWeighted
open scoped BigOperators
open MvPolynomial BooleanSection

abbrev F := ZMod 2
abbrev Poly (I : Type*) := MvPolynomial I F

def value {I : Type*} (P : Poly I) (x : I → Bool) : F :=
  eval (fun i => bitValue (x i)) P

def Represents {I : Type*} (f : (I → Bool) → Bool) (d : ℕ) : Prop :=
  ∃ P : Poly I, P.totalDegree ≤ d ∧ ∀ x, value P x = bitValue (f x)

inductive LocalTree (I : Type*) where
  | leaf (b : Bool)
  | ask (i : I) (zero one : LocalTree I)

namespace LocalTree
variable {I : Type*}

def run (x : I → Bool) : LocalTree I → Bool
  | .leaf b => b
  | .ask i z o => if x i then run x o else run x z

def depth : LocalTree I → ℕ
  | .leaf _ => 0
  | .ask _ z o => 1 + max z.depth o.depth

noncomputable def polynomial : LocalTree I → Poly I
  | .leaf b => C (bitValue b)
  | .ask i z o => (1-X i)*z.polynomial + X i*o.polynomial

theorem correct (t : LocalTree I) (x : I → Bool) :
    value t.polynomial x = bitValue (run x t) := by
  induction t with
  | leaf b => simp [polynomial, run, value]
  | ask i z o hz ho =>
    simp only [polynomial, value, map_add, map_mul, map_sub, map_one, eval_X]
    change (1-bitValue (x i))*value z.polynomial x +
      bitValue (x i)*value o.polynomial x = _
    rw [hz, ho]
    cases h : x i <;> simp [run, h, bitValue]

theorem degree (t : LocalTree I) : t.polynomial.totalDegree ≤ t.depth := by
  induction t with
  | leaf b => simp [polynomial, depth]
  | ask i z o hz ho =>
    have hx : ((1-X i : Poly I)).totalDegree ≤ 1 := by
      exact (totalDegree_sub _ _).trans (by simp)
    apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add hx (hz.trans (le_max_left ..)))
    · apply (totalDegree_mul _ _).trans
      change (X i : Poly I).totalDegree + o.polynomial.totalDegree ≤ 1 + max z.depth o.depth
      rw [totalDegree_X]
      exact Nat.add_le_add_left (ho.trans (le_max_right z.depth o.depth)) 1

theorem represents (t : LocalTree I) (d : ℕ) (h : t.depth ≤ d) :
    Represents (fun x => run x t) d :=
  ⟨t.polynomial, (degree t).trans h, correct t⟩
end LocalTree

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The canonical square-free representative cannot increase total degree. -/
theorem multilinear_degree (P : Poly I) :
    (BooleanMultilinear.linearize P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [← P.support_sum_monomial_coeff]
  rw [BooleanMultilinear.linearize_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [BooleanMultilinear.linearize_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  apply (totalDegree_finset_prod _ _).trans
  apply le_trans _ (le_totalDegree hd)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : d i = 0
  · simp [h]
  · simp [h]
    omega

theorem square_free (f : (I → Bool) → Bool) (d : ℕ) (h : Represents f d) :
    ∃ P : Poly I, (∀ i, P.degreeOf i ≤ 1) ∧ P.totalDegree ≤ d ∧
      ∀ x, value P x = bitValue (f x) := by
  obtain ⟨P, hp, he⟩ := h
  exact ⟨BooleanMultilinear.linearize P, BooleanMultilinear.linearize_degree P,
    (multilinear_degree P).trans hp,
    fun x => (BooleanMultilinear.value P x).trans (he x)⟩

/-- Summation over the full cube annihilates every polynomial below its
dimension. This uses all Boolean tables, including tables of weight > 1. -/
theorem cube_sum_zero (P : Poly I) (h : P.totalDegree < Fintype.card I) :
    (∑ x : I → Bool, value P x) = 0 := by
  rw [← P.support_sum_monomial_coeff]
  simp only [value, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨i, hi⟩ := P.exists_degree_lt 1 (by simpa using h) hd
  have di : d i = 0 := by omega
  simp only [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [← Finset.mul_sum,
    ← (Fintype.prod_sum (fun (j : I) (b : Bool) => (bitValue (R:=F) b)^(d j)))]
  suffices (∏ j : I, ∑ b : Bool, (bitValue (R:=F) b)^(d j)) = 0 by
    rw [this, mul_zero]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa [di] using (CharTwo.two_eq_zero (R:=F))

theorem zero_indicator_degree (P : Poly I)
    (h : ∀ x, value P x = if x = (fun _ => false) then 1 else 0) :
    Fintype.card I ≤ P.totalDegree := by
  by_contra! small
  have z := cube_sum_zero P small
  simp_rw [h] at z
  simp at z

#print axioms LocalTree.represents
#print axioms square_free
#print axioms zero_indicator_degree
end Paper7.GlobalWeighted
