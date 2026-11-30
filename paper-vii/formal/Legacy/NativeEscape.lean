import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! Local kernels of E1, E3 and E4. The finite-precision implementation,
the geometric lower-bound transfer and bit cost estimates are proved in prose. -/

namespace NativeEscape

open scoped BigOperators

section Sharpen

variable {R : Type*} [CommRing R]

def sharpen (x : R) : R := x ^ 2 * (3 - 2 * x)

def sharpenIter : ℕ → R → R
  | 0, x => x
  | n + 1, x => sharpen (sharpenIter n x)

/-- Each update squares the error at each of the two Boolean fixed points. -/
theorem square_error (x b : R) (hb : b = 0 ∨ b = 1) :
    (x - b) ^ 2 ∣ sharpen x - b := by
  rcases hb with rfl | rfl
  · refine ⟨3 - 2 * x, ?_⟩
    simp [sharpen]
  · refine ⟨-(1 + 2 * x), ?_⟩
    unfold sharpen
    ring

/-- Uniformly over a commutative ring, n cubic steps raise the known
error factor to its 2^n-th power. -/
theorem iter_error (n : ℕ) (x b : R) (hb : b = 0 ∨ b = 1) :
    (x - b) ^ (2 ^ n) ∣ sharpenIter n x - b := by
  induction n with
  | zero => simp [sharpenIter]
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨z, hz⟩ := square_error (sharpenIter n x) b hb
    refine ⟨c ^ 2 * z, ?_⟩
    change sharpen (sharpenIter n x) - b = _
    rw [hz, hc, Nat.pow_succ, pow_mul]
    ring

end Sharpen

section Contrast

variable {V E A : Type*}

def chosen (plain : V → E → A) (side special : V → Bool) (v : V) (e : E) :
    Bool ⊕ A :=
  if special v then Sum.inl (side v) else Sum.inr (plain v e)

/-- The two special labels are distinct from all ordinary labels. In a
properly bipartite graph without isolated vertices, equality on every edge
eliminates every term using even one special tuple. -/
theorem consistent_iff_ordinary (left right : E → V) (side special : V → Bool)
    (plain : V → E → A) (proper : ∀ e, side (left e) ≠ side (right e))
    (covered : ∀ v, ∃ e, v = left e ∨ v = right e) :
    (∀ e, chosen plain side special (left e) e = chosen plain side special (right e) e) ↔
      (∀ v, special v = false) ∧ (∀ e, plain (left e) e = plain (right e) e) := by
  constructor
  · intro consistent
    have edgeOrd : ∀ e, special (left e) = false ∧ special (right e) = false := by
      intro e
      have h := consistent e
      cases hl : special (left e) <;> cases hr : special (right e) <;>
        simp_all [chosen]
    have ordinary : ∀ v, special v = false := by
      intro v
      obtain ⟨e, rfl | rfl⟩ := covered v
      · exact (edgeOrd e).1
      · exact (edgeOrd e).2
    exact ⟨ordinary, fun e => by simpa [chosen, ordinary] using consistent e⟩
  · rintro ⟨ordinary, h⟩ e
    simp [chosen, ordinary, h]

end Contrast

section Marginals

variable {R I A : Type*} [CommSemiring R] [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A]

/-- Scanning the entries of a normalized simple tensor for one fixed port
label recovers its corresponding factor entry. This lemma uses the literal
sum over input tuples, so the factorization is a mathematical witness only. -/
theorem pinned_marginal (f : I → A → R) (unitSum : ∀ i, ∑ a, f i a = 1)
    (k : I) (a : A) :
    (∑ x : I → A, if x k = a then ∏ i, f i (x i) else 0) = f k a := by
  classical
  let pin (i : I) (u : A) : R := if i = k then (if u = a then 1 else 0) else 1
  let g (i : I) (u : A) := f i u * pin i u
  calc
    _ = ∑ x : I → A, ∏ i, g i (x i) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [g, Finset.prod_mul_distrib, pin, Finset.prod_ite_eq',
        Finset.mem_univ, if_true]
      split <;> simp_all
    _ = ∏ i, ∑ u, g i u := (Fintype.prod_sum g).symm
    _ = ∏ i, (if i = k then f k a else 1) := by
      apply Finset.prod_congr rfl
      intro i hi
      by_cases h : i = k
      · subst i
        simp [g, pin, mul_ite]
      · simp [g, pin, h, unitSum]
    _ = f k a := by simp

end Marginals

section BinaryDensity

/-- Odd two-entry totals give a simultaneous choice of one even marginal
per port. Their product has at least one factor two for every port. -/
theorem binary_density_guard {I : Type*} [Fintype I] (m : I → Bool → ℤ)
    (oddTotal : ∀ i, (m i false + m i true) % 2 = 1) :
    ∃ bits : I → Bool, (2 : ℤ) ^ Fintype.card I ∣ ∏ i, m i (bits i) := by
  classical
  have pick (i : I) : ∃ b : Bool, (2 : ℤ) ∣ m i b := by
    by_cases he : (2 : ℤ) ∣ m i false
    · exact ⟨false, he⟩
    · refine ⟨true, ?_⟩
      have h := oddTotal i
      omega
  choose bits hb using pick
  refine ⟨bits, ?_⟩
  simpa using (Finset.prod_dvd_prod_of_dvd (s := Finset.univ)
    (fun _ : I => (2 : ℤ)) (fun i => m i (bits i)) (fun i _ => hb i))

end BinaryDensity

section Packets

variable {R : Type*} [CommRing R]

/-- The exact row-side Boolean summation in the original deformation. -/
theorem row_sum {I : Type*} [Fintype I] [DecidableEq I]
    (weight : I → Bool → R) (argument : I → R) :
    (∑ y : I → Bool, ∏ i, weight i (y i) *
      (if y i then argument i else 1 - argument i)) =
    ∏ i, (weight i false + (weight i true - weight i false) * argument i) := by
  classical
  let f (i : I) (b : Bool) := weight i b * (if b then argument i else 1 - argument i)
  calc
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum f).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [f, Fintype.univ_bool]
      ring

/-- The block-diagonal packet contraction after the rows and columns
are grouped. The local argument may depend on all bits of its own packet.
This is the exact finite sum in E4.1, with the common scalar suppressed. -/
theorem packet_deformation {P : Type*} [Fintype P] [DecidableEq P]
    {I J : P → Type*} [∀ p, Fintype (I p)] [∀ p, DecidableEq (I p)]
    [∀ p, Fintype (J p)] [∀ p, DecidableEq (J p)]
    (row : (p : P) → I p → Bool → R) (col : (p : P) → J p → Bool → R)
    (arg : (p : P) → (J p → Bool) → I p → R) :
    (∑ x : (p : P) → J p → Bool, ∑ y : (p : P) → I p → Bool,
       ∏ p, (∏ j, col p j (x p j)) * ∏ i, row p i (y p i) *
               (if y p i then arg p (x p) i else 1 - arg p (x p) i)) =
    ∏ p, ∑ x : J p → Bool, (∏ j, col p j (x j)) *
       ∏ i, (row p i false + (row p i true - row p i false) * arg p x i) := by
  classical
  let f (p : P) (x : J p → Bool) (y : I p → Bool) :=
    (∏ j, col p j (x j)) * ∏ i, row p i (y i) *
      (if y i then arg p x i else 1 - arg p x i)
  calc
    _ = ∑ x : (p : P) → J p → Bool, ∏ p, ∑ y : I p → Bool, f p (x p) y := by
      apply Finset.sum_congr rfl
      intro x hx
      exact (Fintype.prod_sum (fun p y => f p (x p) y)).symm
    _ = ∏ p, ∑ x : J p → Bool, ∑ y : I p → Bool, f p x y :=
      (Fintype.prod_sum (fun p x => ∑ y : I p → Bool, f p x y)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro x hx
      simp only [f, ← Finset.mul_sum, row_sum]

end Packets

end NativeEscape

#print axioms NativeEscape.square_error
#print axioms NativeEscape.iter_error
#print axioms NativeEscape.consistent_iff_ordinary
#print axioms NativeEscape.pinned_marginal
#print axioms NativeEscape.binary_density_guard
#print axioms NativeEscape.row_sum
#print axioms NativeEscape.packet_deformation
