import Paper7.FinitePrecisionMarginals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! Canonical dense tables store the lowest numbered port in the
least significant radix position. To sum one marginal, insert its
fixed label between the lower and upper digits of a running rank. -/
noncomputable section
namespace Paper7.DenseMarginalFile
open ProductContraction
open scoped BigOperators

def low (q : ℕ) {d : ℕ} (i : Fin d) := q ^ i.val
def high (q : ℕ) {d : ℕ} (i : Fin d) := q ^ (d - (i.val + 1))

theorem dimensions (q : ℕ) {d : ℕ} (i : Fin d) : (high q i * q) * low q i = q ^ d := by
  unfold high low
  rw [← pow_succ, ← pow_add]
  congr 1
  have := i.isLt
  omega

def layout (q : ℕ) {d : ℕ} (i : Fin d) :
    (Fin (high q i) × Fin q) × Fin (low q i) ≃ Fin (q ^ d) :=
  (((finProdFinEquiv).prodCongr (Equiv.refl _)).trans finProdFinEquiv).trans (finCongr (dimensions q i))

def insert {q d : ℕ} (i : Fin d) (a : Fin q) (j : Fin (high q i * low q i)) : Fin (q ^ d) :=
  let u := finProdFinEquiv.symm j
  layout q i ((u.1, a), u.2)

theorem address {q d : ℕ} (i : Fin d) (a : Fin q) (j : Fin (high q i * low q i)) :
    (insert i a j).val = j.val % low q i + low q i * (a.val + q * (j.val / low q i)) := rfl

theorem selected {q d : ℕ} (i : Fin d) (u : Fin (high q i)) (a : Fin q) (v : Fin (low q i)) :
    finFunctionFinEquiv.symm (layout q i ((u, a), v)) i = a := by
  apply Fin.ext
  have pq : 0 < q := Nat.zero_lt_of_lt a.isLt
  have ps : 0 < low q i := Nat.pow_pos pq
  change (v.val + low q i * (a.val + q * u.val)) / low q i % q = a.val
  rw [Nat.add_mul_div_left _ _ ps, Nat.div_eq_of_lt v.isLt, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]

theorem fiber_sum {q d : ℕ} {R : Type} [CommSemiring R] (T : (Fin d → Fin q) → R)
    (i : Fin d) (a : Fin q) :
    (∑ j : Fin (high q i * low q i), T (finFunctionFinEquiv.symm (insert i a j))) =
      marginal T i a := by
  let e := (layout q i).trans finFunctionFinEquiv.symm
  rw [marginal, ← e.sum_comp]
  rw [← finProdFinEquiv.sum_comp (fun j : Fin (high q i * low q i) => T (finFunctionFinEquiv.symm (insert i a j)))]
  simp only [Fintype.sum_prod_type, insert, Equiv.symm_apply_apply, e, Equiv.trans_apply, selected]
  simp

theorem all_label_reads {q d : ℕ} (i : Fin d) :
    (∑ _ : Fin q, high q i * low q i) = q ^ d := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← dimensions q i]
  ac_rfl

end Paper7.DenseMarginalFile
#print axioms Paper7.DenseMarginalFile.fiber_sum
#print axioms Paper7.DenseMarginalFile.all_label_reads
