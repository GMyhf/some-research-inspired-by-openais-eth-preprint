import Paper7.FinitePrecisionNewton
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Finite-word semantics of the terminal division criterion

Intermediate widths are explicit. A reciprocal instruction requires a
pointwise two-sided inverse at its actual width. The final division acts on the
canonical unsigned representative of its input word. No bound on the size of
the arithmetic circuit is part of the minimum-exponent question.
-/

namespace Paper7.FinitePrecision

abbrev Word (w : ℕ) := ZMod (2^w)

variable {ι : Type*} {side : ι → ℕ}

def narrow {w v : ℕ} (h : v ≤ w) : Word w →+* Word v :=
  ZMod.castHom (pow_dvd_pow 2 h) (Word v)

/-- Primitive word instructions, with numerical tables as their semantics.
The input instruction reads an original integer coordinate at its designated
working width. Ordinary registers can be projected downward. -/
inductive WordGate (side : ι → ℕ) : (w : ℕ) → (Box side → Word w) → Prop
  | input (w : ℕ) (i : ι) : WordGate side w (fun x => ((x i).val : Word w))
  | constant (w : ℕ) (z : ℤ) : WordGate side w (fun _ => (z : Word w))
  | add {w f g} : WordGate side w f → WordGate side w g →
      WordGate side w (fun x => f x + g x)
  | sub {w f g} : WordGate side w f → WordGate side w g →
      WordGate side w (fun x => f x - g x)
  | mul {w f g} : WordGate side w f → WordGate side w g →
      WordGate side w (fun x => f x * g x)
  | reciprocal {w f g} : WordGate side w f → (∀ x, f x * g x = 1) → WordGate side w g
  | project {w v f} (h : v ≤ w) : WordGate side w f →
      WordGate side v (fun x => narrow h (f x))

def evaluateWord (w : ℕ) (P : MvPolynomial ι ℤ) (x : Box side) : Word w :=
  (MvPolynomial.eval (fun i => ((x i).val : ℤ)) P : ℤ)

theorem unit_reciprocal_power {R : Type*} [CommMonoid R] [Fintype Rˣ]
    (a b : R) (hab : a * b = 1) : a ^ (Fintype.card Rˣ - 1) = b := by
  let u := Units.mkOfMulEqOne a b hab
  have ht := congrArg Units.val (pow_card_eq_one (x := u))
  have hpow : a ^ Fintype.card Rˣ = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using ht
  have hc := Fintype.card_pos (α := Rˣ)
  have hone : a ^ (Fintype.card Rˣ-1) * a = 1 := by
    rw [← pow_succ, Nat.sub_one_add_one_eq_of_pos hc, hpow]
  calc
    a ^ (Fintype.card Rˣ-1) = a ^ (Fintype.card Rˣ-1) * (a*b) := by rw [hab, mul_one]
    _ = b := by rw [← mul_assoc, hone, one_mul]

/-- Every finite-word circuit with the given operations represents one integer
polynomial modulo its output width, including arbitrary legal unit inversions. -/
theorem wordGate_representation {w : ℕ} {f : Box side → Word w}
    (hf : WordGate side w f) : ∃ P : MvPolynomial ι ℤ, evaluateWord w P = f := by
  classical
  induction hf with
  | input w i => exact ⟨MvPolynomial.X i, by ext x; simp [evaluateWord]⟩
  | constant w z => exact ⟨MvPolynomial.C z, by ext x; simp [evaluateWord]⟩
  | add hf hg ihf ihg =>
    obtain ⟨P, rfl⟩ := ihf
    obtain ⟨Q, rfl⟩ := ihg
    exact ⟨P + Q, by ext x; simp [evaluateWord]⟩
  | sub hf hg ihf ihg =>
    obtain ⟨P, rfl⟩ := ihf
    obtain ⟨Q, rfl⟩ := ihg
    exact ⟨P - Q, by ext x; simp [evaluateWord]⟩
  | mul hf hg ihf ihg =>
    obtain ⟨P, rfl⟩ := ihf
    obtain ⟨Q, rfl⟩ := ihg
    exact ⟨P * Q, by ext x; simp [evaluateWord]⟩
  | @reciprocal w f g hf hinv ih =>
    obtain ⟨P, rfl⟩ := ih
    refine ⟨P ^ (Fintype.card (Word w)ˣ-1), ?_⟩
    funext x
    simpa [evaluateWord] using unit_reciprocal_power (evaluateWord w P x) (g x) (hinv x)
  | @project w v f h hf ih =>
    obtain ⟨P, rfl⟩ := ih
    exact ⟨P, by ext x; simp [evaluateWord]⟩

/-- Conversely, every integer polynomial has a finite-word program at each width. -/
theorem polynomial_wordGate (w : ℕ) (P : MvPolynomial ι ℤ) :
    WordGate side w (evaluateWord w P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C z =>
    convert WordGate.constant (side := side) w z using 1
    funext x
    simp [evaluateWord]
  | add p q hp hq =>
    convert WordGate.add hp hq using 1
    funext x
    simp [evaluateWord]
  | mul_X p i hp =>
    convert WordGate.mul hp (WordGate.input (side := side) w i) using 1
    funext x
    simp [evaluateWord]

/-- Canonical public exact shift. Its legality is expressed separately and is
tested on the actual numerator word, before this map is applied. -/
def publicShift (p a : ℕ) (word : Word (a+p)) : Word p :=
  (word.val / 2^a : ℕ)

def WordTerminal (p a : ℕ) (f : Box side → ℤ) : Prop :=
  ∃ g : Box side → Word (a+p), WordGate side (a+p) g ∧
    ∀ x, 2^a ∣ (g x).val ∧ publicShift p a (g x) = (f x : Word p)

theorem wordShift_iff (p a : ℕ) (z : ℤ) (word : Word (a+p)) :
    (2^a ∣ word.val ∧ publicShift p a word = (z : Word p)) ↔
    (word.val : ℤ) ≡ 2^a * z [ZMOD (2 : ℤ)^(a+p)] := by
  have hpos : (0 : ℤ) < 2^a := by positivity
  have hdiv : 2^a ∣ word.val ↔ (2 : ℤ)^a ∣ (word.val : ℤ) := by
    exact_mod_cast (Iff.rfl : 2^a ∣ word.val ↔ 2^a ∣ word.val)
  have hq : publicShift p a word = (z : Word p) ↔
      (word.val : ℤ) / 2^a ≡ z [ZMOD (2 : ℤ)^p] := by
    have e := ZMod.intCast_eq_intCast_iff (↑(word.val / 2^a : ℕ) : ℤ) z (2^p)
    simp only [Int.cast_natCast] at e
    rw [Int.natCast_ediv] at e
    simpa only [publicShift, Nat.cast_pow, Nat.cast_ofNat] using e
  rw [hdiv, hq]
  constructor
  · rintro ⟨hd, hh⟩
    simpa only [pow_add, Int.mul_ediv_cancel' hd] using
      (Int.ModEq.mul_left' (c := (2 : ℤ)^a) hh)
  · intro h
    obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp h.symm
    have heq : (word.val : ℤ) = 2^a * (z + 2^p*t) := by rw [ht, pow_add]; ring
    rw [heq, Int.mul_ediv_cancel_left _ hpos.ne']
    exact ⟨dvd_mul_right _ _, Int.modEq_add_fac_self⟩

theorem evaluateWord_residue (w : ℕ) (P : MvPolynomial ι ℤ) (x : Box side) :
    ((evaluateWord w P x).val : ℤ) ≡ MvPolynomial.eval (fun i => ((x i).val : ℤ)) P
      [ZMOD (2 : ℤ)^w] := by
  have h := (ZMod.intCast_eq_intCast_iff ((evaluateWord w P x).val : ℤ)
    (MvPolynomial.eval (fun i => ((x i).val : ℤ)) P) (2^w)).mp
    (by simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val (evaluateWord w P x))
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

theorem wordTerminal_iff_terminal (p a : ℕ) (f : Box side → ℤ) :
    WordTerminal p a f ↔ Terminal p a f := by
  rw [terminal_iff_numerator]
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨P, rfl⟩ := wordGate_representation hg
    refine ⟨P, fun x => (evaluateWord_residue _ _ _).symm.trans ?_⟩
    exact (wordShift_iff p a (f x) _).mp (h x)
  · rintro ⟨P, h⟩
    refine ⟨evaluateWord (a+p) P, polynomial_wordGate _ _, fun x => ?_⟩
    exact (wordShift_iff p a (f x) _).mpr ((evaluateWord_residue _ _ _).trans (h x))

variable [Fintype ι] [DecidableEq ι]

/-- Exact optimum for computations over the finite words themselves. -/
theorem least_word_terminal_exponent (p : ℕ) (f : Box side → ℤ) :
    IsLeast {a | WordTerminal p a f} (terminalPrice p f) := by
  simpa only [wordTerminal_iff_terminal] using least_terminal_exponent p f

#print axioms wordGate_representation
#print axioms polynomial_wordGate
#print axioms wordShift_iff
#print axioms evaluateWord_residue
#print axioms wordTerminal_iff_terminal
#print axioms least_word_terminal_exponent

end Paper7.FinitePrecision
