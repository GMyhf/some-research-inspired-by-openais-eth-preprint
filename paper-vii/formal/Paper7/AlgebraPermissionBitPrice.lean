import Paper7.AlgebraPermissionDegree
import Paper7.AlgebraMaskRank

/-! The single global bit of signed, weighted, separated residue words
on the ordinary permission CNF. The low-degree mask bound is in the
residue field. Its cost is an explicit truncated sum of binomials. -/

namespace Paper7.PermissionBitPrice

open Finset MaskRank PermissionDegree WordRestriction
open scoped BigOperators Classical

def terms (t j : ℕ) := t * (j + 1) ^ 2
def capacity (B d : ℕ) := ∑ h ∈ range (min B d + 1), B.choose h

theorem admissible_count (t j : ℕ) :
    Nat.card {a : Mask t (j + 1) // admissible (fun _ => 0) (2 ^ j) a} ≤
      capacity (terms t j) (2 ^ j) := by
  let A := {a : Mask t (j + 1) // admissible (fun _ => 0) (2 ^ j) a}
  let T := Fin t × Fin (j + 1) × Fin (j + 1)
  have B : Fintype.card T = terms t j := by simp [T, terms, sq]
  let embed : Fin t × Fin (j+1) ↪ T :=
    ⟨fun v => (v.1, v.2, 0), fun _ _ h => congrArg (fun z : T => (z.1, z.2.1)) h⟩
  let mask (z : A) := z.val.map embed
  have bounded (z : A) : (mask z).card ≤ min (terms t j) (2 ^ j) := by
    refine le_min ((card_le_univ _).trans_eq B) ?_
    rw [show (mask z).card = z.val.card from card_map _]
    have weights := sum_le_sum (s := z.val) (g := fun ib => 2 ^ (0 + ib.2.val))
      (fun ib _ => Nat.one_le_two_pow (n := 0 + ib.2.val))
    exact (by simpa only [sum_const, nsmul_eq_mul, mul_one] using weights :
      z.val.card ≤ cost (fun _ => 0) z.val).trans z.property.2
  let classify (z : A) : Σ n : Fin (min (terms t j) (2 ^ j) + 1), DecisionMinor.Slice T n.val :=
    ⟨⟨(mask z).card, Nat.lt_succ_of_le (bounded z)⟩, ⟨mask z, rfl⟩⟩
  have distinct : Function.Injective classify := by
    intro v z h
    have m := congrArg (fun z : Σ n : Fin (min (terms t j) (2 ^ j) + 1), DecisionMinor.Slice T n.val =>
      z.2.val) h
    exact Subtype.ext (Finset.map_injective embed m)
  have num := Fintype.card_le_of_injective classify distinct
  rw [Fintype.card_sigma] at num
  simp only [DecisionMinor.size, B] at num
  rw [Nat.card_eq_fintype_card, capacity, ← Fin.sum_univ_eq_sum_range]
  exact num

variable {t d : ℕ}
abbrev Word (d : ℕ) := ZMod (2 ^ (d + 1))

theorem observed_rank {X Y : Type} [Fintype X] [Fintype Y] (l : Matrix X (Fin t) (Word d))
    (r : Matrix (Fin t) Y (Word d)) :
    ((l * r).map (wordBit d)).rank ≤ capacity (terms t d) (2 ^ d) := by
  have bound := extremal_bound (fun _ : Fin t => 0) (Nat.lt_succ_self d) l r
  have one : Matrix.diagonal (fun _ : Fin t => (2 : Word d) ^ 0) = 1 := by simp
  rw [one, Matrix.mul_one] at bound
  exact bound.trans ((mask_bound _ _).trans (admissible_count t d))

variable {N k K u : ℕ} {A : Type} [Fintype A] [DecidableEq A]
  (s : Source N k K u A) (word : CopyCuts.Port N K → HeavyWords.Word u A)
  (owned : ∀ p, word (pin s p) = s.words p.2)
  (coord : Fin t → Fin (u+1))
  (family : (i : Fin t) → (a : A) → ({p : CopyCuts.Port N K // word p (coord i) = a} → Bool) → Word d)
  (weight : Fin t → Word d)

def output (x : Input N K) : F₂ := wordBit d (∑ i, weight i * entrances word coord family x i)

include owned in
theorem original (root : Fin N) (large : 2 ≤ N) :
    (Parity s root (output word coord family weight) →
      2^k ≤ capacity (terms t d) (2^d)) ∧
    (Promised s root (output word coord family weight) →
      k.choose (k / 2) ≤ capacity (terms t d) (2^d)) := by
  obtain ⟨l, r, fact⟩ := realized s word owned coord family
  let M : Matrix (Side k) (Side k) F₂ := fun x y => output word coord family weight (setting s x y)
  let L : Matrix (Side k) (Fin t) (Word d) := fun x i => weight i * l x i
  let R : Matrix (Fin t) (Side k) (Word d) := fun i y => r y i
  have eq : M = (L * R).map (wordBit d) := by
    ext x y
    change wordBit d _ = wordBit d _
    apply congrArg
    change _ = ∑ i, (weight i * l x i) * r y i
    apply sum_congr rfl
    intro i _
    rw [fact, mul_assoc]
  have cap : M.rank ≤ capacity (terms t d) (2 ^ d) := eq ▸ observed_rank L R
  have model := models s root large
  constructor
  · intro correct
    have full := SwitchRank.integral_rank (RingHom.id F₂) (RingHom.id F₂) Function.injective_id
      (by decide) (fun _ => true) M (fun x y => (correct x y).trans (congrArg (fun z : ℕ => (z : F₂)) (model x y)))
    change M.rank = 2 ^ Fintype.card (Fin k) at full
    simpa only [full, Fintype.card_fin] using cap
  · intro correct
    have lower := DecisionMinor.rank_lower (RingHom.id F₂) (RingHom.id F₂) Function.injective_id
      (fun _ => true) (k / 2) M (by
        intro x y
        have value := model (DecisionMinor.bits x) (DecisionMinor.bits y)
        exact (correct x y).trans (congrArg (fun z : ℕ => (z : F₂)) value))
    change (Fintype.card (Fin k)).choose (k / 2) ≤ M.rank at lower
    simpa only [Fintype.card_fin] using lower.trans cap

#print axioms admissible_count
#print axioms observed_rank
#print axioms original

end Paper7.PermissionBitPrice
