import Paper7.AlgebraPermissionDegree
import Paper7.FinitePrecisionWord

/-! A certified public quotient of an integral separated numerator keeps
the original rank bound. The final bit uses the actual numerator at its
specified precision. -/

namespace Paper7.PermissionExactShift

open Finset PermissionDegree WordRestriction FinitePrecision
open scoped Classical BigOperators

theorem bit_word (a : ℕ) (n v : ℤ) (legal : n = 2^a * v) :
    2^a ∣ ((n : Word (a+1)).val) ∧ publicShift 1 a (n : Word (a+1)) = (v : Word 1) := by
  apply (wordShift_iff ..).mpr
  rw [←legal]
  have same := (ZMod.intCast_eq_intCast_iff (((n : Word (a+1)).val : ℕ) : ℤ) n (2^(a+1))).mp
    (by simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val (n : Word (a+1)))
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using same

variable {N k K u t : ℕ} {A O L F : Type} [Fintype A] [DecidableEq A]
  [CommRing O] [Field L] [Field F] (s : Source N k K u A) (root : Fin N) (large : 2 ≤ N)
  (word : CopyCuts.Port N K → HeavyWords.Word u A) (owned : ∀ p, word (pin s p) = s.words p.2)
  (coord : Fin t → Fin (u+1))
  (family : (i : Fin t) → (a : A) → ({p : CopyCuts.Port N K // word p (coord i) = a} → Bool) → L)
  (weight : Fin t → L) (φ : O →+* L) (ψ : O →+* F) (inj : Function.Injective φ)

noncomputable abbrev numerator (s : Source N k K u A) (v : Input N K → O) : Matrix (Side k) (Side k) O :=
  fun x y => v (setting s x y)

include owned large inj in
theorem original (a : ℕ) (two : (2 : L) ≠ 0) (v : Input N K → O)
    (legal : ∀ x y, (2 : O)^a ∣ numerator s v x y)
    (assembled : ∀ x y, φ (numerator s v x y) =
      ∑ i, weight i * entrances word coord family (setting s x y) i) :
    ∃ Q : Matrix (Side k) (Side k) O, (∀ x y, (2 : O)^a * Q x y = numerator s v x y) ∧
    (φ.mapMatrix Q).rank ≤ t ∧
      (((2 : F) = 0) → (∀ x y, ψ (Q x y) = (CopyCuts.countCNF root (setting s x y) : F)) → 2^k ≤ t) ∧
      ((∀ x y : DecisionMinor.Slice (Fin k) (k/2), ψ (Q (DecisionMinor.bits x) (DecisionMinor.bits y)) =
        (CopyCuts.countCNF root (setting s (DecisionMinor.bits x) (DecisionMinor.bits y)) : F)) → k.choose (k/2) ≤ t) := by
  choose Q h using legal
  obtain ⟨l, r, fact⟩ := realized s word owned coord family
  let left : Matrix (Side k) (Fin t) L := fun x i => ((2 : L)^a)⁻¹ * weight i * l x i
  let right : Matrix (Fin t) (Side k) L := fun i y => r y i
  have eq : φ.mapMatrix Q = left * right := by
    ext x y
    have n := assembled x y
    rw [h, map_mul, map_pow, map_ofNat] at n
    have nz := pow_ne_zero a two
    change φ (Q x y) = ∑ i, (((2 : L)^a)⁻¹ * weight i * l x i) * r y i
    calc
      _ = ((2:L)^a)⁻¹ * ((2:L)^a * φ (Q x y)) := by rw [←mul_assoc, inv_mul_cancel₀ nz, one_mul]
      _ = _ := by rw [n, Finset.mul_sum]; apply sum_congr rfl; intro i _; rw [fact]; ring
  have upper : (φ.mapMatrix Q).rank ≤ t := by
    rw [eq]
    simpa using (Matrix.rank_mul_le_left left right).trans left.rank_le_card_width
  refine ⟨Q,fun x y => (h x y).symm, upper, ?_, ?_⟩
  · intro twoF correct
    have full := SwitchRank.integral_rank φ ψ inj twoF (fun _ => true) Q
      (fun x y => (correct x y).trans (congrArg (fun z : ℕ => (z : F)) (models s root large x y)))
    simpa only [full, Fintype.card_fin] using upper
  · intro correct
    let low := DecisionMinor.rank_lower φ ψ inj (fun _ => true) (k/2) Q
      (fun x y => (correct x y).trans (congrArg (fun z : ℕ => (z : F)) (models s root large _ _)))
    simpa only [Fintype.card_fin] using low.trans upper

#print axioms bit_word
#print axioms original

end Paper7.PermissionExactShift
