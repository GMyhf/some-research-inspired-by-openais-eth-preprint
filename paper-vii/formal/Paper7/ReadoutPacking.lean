import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# A rank-one product with an explicit whole-word decoder

Each original owner reads one binary digit. In the residue ring with modulus
`(2^w)^2`, products of two payload terms vanish. The standard representative
of the product stores the complete input in its high half. All maps and word
sizes are explicit.
-/

namespace Paper7.ReadoutPacking

open scoped BigOperators

/-- Multiplication of square-zero perturbations reduces to addition of payloads. -/
theorem product_one_add_squareZero {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (z : R) (hz : z * z = 0) (a : ι → R) :
    ∏ i ∈ s, (1 + z * a i) = 1 + z * ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    calc
      _ = 1 + z * (a i + ∑ j ∈ s, a j) + (z * z) * (a i * ∑ j ∈ s, a j) := by ring
      _ = _ := by rw [hz, zero_mul, add_zero]

/-- `w` original binary inputs. -/
abbrev Bits (w : ℕ) := Fin w → Fin 2

/-- The finite ring uses a word with precisely `2*w` binary positions. -/
abbrev Word (w : ℕ) := ZMod (2 ^ w * 2 ^ w)

def scale (w : ℕ) : Word w := ((2 ^ w : ℕ) : Word w)

theorem scale_mul_self (w : ℕ) : scale w * scale w = 0 := by
  unfold scale
  rw [← Nat.cast_mul]
  exact ZMod.natCast_self _

/-- One local owner sees only its own digit. -/
def localFactor {w : ℕ} (i : Fin w) (digit : Fin 2) : Word w :=
  1 + scale w * ((digit.val * 2 ^ i.val : ℕ) : Word w)

def packed {w : ℕ} (u : Bits w) : Word w := ∏ i : Fin w, localFactor i (u i)

/-- The canonical payload is the ordinary little-endian binary expansion. -/
theorem packed_eq_cast {w : ℕ} (u : Bits w) :
    packed u = ((1 + 2 ^ w * (finFunctionFinEquiv u).val : ℕ) : Word w) := by
  unfold packed localFactor
  rw [product_one_add_squareZero Finset.univ (scale w) (scale_mul_self w)]
  rw [finFunctionFinEquiv_apply]
  simp [scale, Nat.cast_sum]

/-- The standard representative lies below the word modulus before reducing. -/
theorem packed_val {w : ℕ} (hw : 0 < w) (u : Bits w) :
    (packed u).val = 1 + 2 ^ w * (finFunctionFinEquiv u).val := by
  rw [packed_eq_cast]
  apply ZMod.val_natCast_of_lt
  have hb : 1 < (2 : ℕ) ^ w := Nat.one_lt_pow (by omega) (by decide)
  let n := (finFunctionFinEquiv u).val
  have hn : n < 2 ^ w := (finFunctionFinEquiv u).isLt
  calc
    1 + 2 ^ w * n < 2 ^ w + 2 ^ w * n := Nat.add_lt_add_right hb _
    _ = 2 ^ w * (n + 1) := by ring
    _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_left _ hn

/-- Read the high half, then interpret it in binary. This function is total
also on words that never occur as valid products. -/
def decode {w : ℕ} (z : Word w) : Bits w :=
  finFunctionFinEquiv.symm ⟨z.val / 2 ^ w % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem decode_packed {w : ℕ} (hw : 0 < w) (u : Bits w) :
    decode (packed u) = u := by
  unfold decode
  apply (Equiv.symm_apply_eq _).mpr
  apply Fin.ext
  change (packed u).val / 2 ^ w % 2 ^ w = (finFunctionFinEquiv u).val
  rw [packed_val hw, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w)]
  have hb : 1 < (2 : ℕ) ^ w := Nat.one_lt_pow (by omega) (by decide)
  rw [Nat.div_eq_of_lt hb, zero_add, Nat.mod_eq_of_lt (finFunctionFinEquiv u).isLt]

/-- Any predicate is recovered pointwise by running it on the decoded digits. -/
theorem pointwise_universal {w : ℕ} (hw : 0 < w) {A : Type*} (C : Bits w → A) :
    ∀ u, C (decode (packed u)) = C u := fun u => congrArg C (decode_packed hw u)

/-- The two factors have disjoint input types, so a rank-one decomposition
holds across every possible ownership cut. -/
theorem rankOne_every_cut {w : ℕ} (s : Finset (Fin w)) :
    ∃ (L : (s → Fin 2) → Word w) (R : ((sᶜ : Finset (Fin w)) → Fin 2) → Word w),
      ∀ u : Bits w, packed u = L (fun i => u i) * R (fun i => u i) := by
  refine ⟨fun b => ∏ i : s, localFactor i.1 (b i),
    fun b => ∏ i : (sᶜ : Finset (Fin w)), localFactor i.1 (b i), ?_⟩
  intro u
  dsimp only
  rw [Finset.prod_coe_sort s (fun i => localFactor i (u i)),
    Finset.prod_coe_sort (sᶜ : Finset (Fin w)) (fun i => localFactor i (u i)),
    Finset.prod_mul_prod_compl]
  rfl

theorem word_card (w : ℕ) : Fintype.card (Word w) = 2 ^ (2 * w) := by
  rw [ZMod.card, two_mul, pow_add]

/-- The inverse reads a digit with ordinary natural quotients and remainders. -/
theorem decode_digit {w : ℕ} (z : Word w) (i : Fin w) :
    (decode z i).val = (z.val / 2 ^ w % 2 ^ w) / 2 ^ i.val % 2 := rfl

/-- A local table is the stated binary weight, including the base-one marker. -/
theorem localFactor_eq_cast {w : ℕ} (i : Fin w) (b : Fin 2) :
    localFactor i b = ((1 + 2 ^ (w + i.val) * b.val : ℕ) : Word w) := by
  simp [localFactor, scale, pow_add]
  ring

/-- A public program record can be supplied in a single fixed factor.
Each witness owner still supplies one factor for its own input bit. -/
theorem public_record_factorization {p w : ℕ} (code : Bits p) (u : Bits w) :
    packed (Fin.append code u) =
      (∏ i : Fin p, localFactor (Fin.castAdd w i) (code i)) *
      (∏ j : Fin w, localFactor (Fin.natAdd p j) (u j)) := by
  unfold packed
  rw [Fin.prod_univ_add]
  simp

/-- A single interpreter receives the fixed program field and the witness
field of the decoded record, at an explicitly enlarged word width. -/
def interpretRecord {p w : ℕ} {A : Type*} (run : Bits p → Bits w → A)
    (z : Word (p + w)) : A :=
  run (fun i => decode z (Fin.castAdd w i)) (fun j => decode z (Fin.natAdd p j))

theorem public_record_correct {p w : ℕ} (hw : 0 < p + w) {A : Type*}
    (run : Bits p → Bits w → A) (code : Bits p) (u : Bits w) :
    interpretRecord run (packed (Fin.append code u)) = run code u := by
  simp [interpretRecord, decode_packed hw]

/-- Two rows of a one-bit predicate witness failure to commute with an
unpinning sum: one of the two rows accepts, and the decoded sum rejects. -/
theorem summing_before_decode_counterexample :
    (∃ b : Fin 2, b = 1) ∧
      decode (packed (w := 1) (fun _ => 0) + packed (w := 1) (fun _ => 1)) 0 = 0 := by
  refine ⟨⟨1, rfl⟩, ?_⟩
  apply Fin.ext
  change (decode _ _).val = 0
  rw [decode_digit, packed_eq_cast, packed_eq_cast, ← Nat.cast_add, ZMod.val_natCast]
  decide

end Paper7.ReadoutPacking

#print axioms Paper7.ReadoutPacking.product_one_add_squareZero
#print axioms Paper7.ReadoutPacking.scale_mul_self
#print axioms Paper7.ReadoutPacking.packed_eq_cast
#print axioms Paper7.ReadoutPacking.packed_val
#print axioms Paper7.ReadoutPacking.decode_packed
#print axioms Paper7.ReadoutPacking.pointwise_universal
#print axioms Paper7.ReadoutPacking.rankOne_every_cut
#print axioms Paper7.ReadoutPacking.word_card
#print axioms Paper7.ReadoutPacking.decode_digit
#print axioms Paper7.ReadoutPacking.localFactor_eq_cast
#print axioms Paper7.ReadoutPacking.public_record_factorization
#print axioms Paper7.ReadoutPacking.public_record_correct
#print axioms Paper7.ReadoutPacking.summing_before_decode_counterexample
