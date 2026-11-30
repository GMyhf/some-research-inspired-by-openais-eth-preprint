import Paper7.AlgebraDecisionMinor
import Mathlib.Data.Nat.Log

/-! Exact integer statistics for a collection of binary path switches. The
decision reads one bit of an explicit word; the count uses at most k further
doublings. Each pair statistic is a product over its genuine owners. -/

namespace Paper7.SwitchDigit

open Finset
open scoped BigOperators Classical

def hit (x target : Bool) : ℕ := (decide (x = target)).toNat
def pair (x y target : Bool) := hit x target * hit y target
def stat {k : ℕ} (s : Fin k → Bool → Bool) (target : Bool) := ∑ i, pair (s i false) (s i true) target
def paths {k : ℕ} (s : Fin k → Bool → Bool) := ∏ i, ((s i false).toNat + (s i true).toNat)

theorem stat_le {k : ℕ} (s : Fin k → Bool → Bool) (target : Bool) : stat s target ≤ k := by
  have bound (x y b : Bool) : pair x y b ≤ 1 := by cases x <;> cases y <;> cases b <;> decide
  simpa only [stat, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
    sum_le_sum (s := univ) (fun (i : Fin k) _ => bound (s i false) (s i true) target)

theorem counted {k : ℕ} (s : Fin k → Bool → Bool) :
    paths s = (if stat s false = 0 then 1 else 0) * 2 ^ stat s true := by
  have entry (x y : Bool) : x.toNat + y.toNat = (if pair x y false = 0 then 1 else 0) * 2 ^ pair x y true := by
    cases x <;> cases y <;> decide
  unfold paths
  simp_rw [entry]
  rw [prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  apply congrArg (· * 2 ^ stat s true)
  by_cases allZero : ∀ i, pair (s i false) (s i true) false = 0
  · simp [allZero, stat]
  · obtain ⟨j, hj⟩ := not_forall.mp allZero
    have one : pair (s j false) (s j true) false ≤ stat s false := single_le_sum (f := fun i => pair (s i false) (s i true) false)
      (fun i _ => Nat.zero_le _) (mem_univ j)
    have nonzero : stat s false ≠ 0 := by omega
    rw [if_neg nonzero]
    exact prod_eq_zero (mem_univ j) (if_neg hj)

def bits (k : ℕ) := Nat.clog 2 (k + 1)
theorem room (k : ℕ) : k < 2 ^ bits k := Nat.le_pow_clog (by decide) (k + 1)

def word {k : ℕ} (s : Fin k → Bool → Bool) : Fin (2 ^ (bits k + 1)) :=
  ⟨2 ^ bits k - stat s false, by rw [pow_succ]; have := Nat.two_pow_pos (bits k); omega⟩

theorem top {k : ℕ} (s : Fin k → Bool → Bool) :
    (word s).val.testBit (bits k) = decide (stat s false = 0) := by
  by_cases h : stat s false = 0
  · simp [word, h, Nat.testBit_two_pow_self]
  · have small : 2 ^ bits k - stat s false < 2 ^ bits k := by have := Nat.two_pow_pos (bits k); omega
    simp [word, h, Nat.testBit_lt_two_pow small]

theorem exact_quotient {k : ℕ} (s : Fin k → Bool → Bool) :
    ((word s).val - (word s).val % 2 ^ bits k) / 2 ^ bits k = ((word s).val.testBit (bits k)).toNat := by
  rw [top]
  have pos := Nat.two_pow_pos (bits k)
  by_cases h : stat s false = 0
  · simp [word, h]
  · have small : 2 ^ bits k - stat s false < 2 ^ bits k := by omega
    simp [word, h, Nat.mod_eq_of_lt small]

theorem decide_paths {k : ℕ} (s : Fin k → Bool → Bool) :
    (word s).val.testBit (bits k) = decide (0 < paths s) := by
  rw [top, counted]
  by_cases h : stat s false = 0 <;> simp [h]

def doubles : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => let y := doubles n x; y + y

theorem doubled (n x : ℕ) : doubles n x = x * 2 ^ n := by
  induction n with
  | zero => simp [doubles]
  | succ n ih => rw [doubles, ih, pow_succ]; ring

theorem whole {k : ℕ} (s : Fin k → Bool → Bool) :
    doubles (stat s true) ((word s).val.testBit (bits k)).toNat = paths s ∧
      paths s < 2 ^ (k + 1) ∧ stat s true ≤ k := by
  rw [doubled, top, counted]
  have bound := stat_le s true
  have small : 2 ^ stat s true < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  by_cases h : stat s false = 0 <;> simp [h, small, bound]

theorem promise {k : ℕ} (s : Fin k → Bool → Bool) (small : paths s ≤ 1) :
    ((word s).val.testBit (bits k)).toNat = paths s := by
  rw [decide_paths]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with h | h <;> simp [h]

variable {P A : Type} [Fintype A] [DecidableEq A]

def unary (owner : P → A) (p : P) (target : Bool) (a : A) (x : {p : P // owner p = a} → Bool) : ℕ :=
  if h : owner p = a then hit (x ⟨p, h⟩) target else 1

theorem unary_product (owner : P → A) (p : P) (target : Bool) (x : P → Bool) :
    (∏ a, unary owner p target a (fun q => x q.val)) = hit (x p) target := by
  rw [prod_eq_single (owner p)]
  · simp [unary]
  · intro a _ ne; simp [unary, Ne.symm ne]
  · simp

def ownedPair (owner : P → A) (p q : P) (target : Bool) (a : A) (x : {p : P // owner p = a} → Bool) :=
  unary owner p target a x * unary owner q target a x

theorem owned_product (owner : P → A) (p q : P) (target : Bool) (x : P → Bool) :
    (∏ a, ownedPair owner p q target a (fun p => x p.val)) = pair (x p) (x q) target := by
  simp only [ownedPair, prod_mul_distrib, unary_product, pair]

#print axioms counted
#print axioms top
#print axioms exact_quotient
#print axioms whole
#print axioms promise
#print axioms owned_product

end Paper7.SwitchDigit
