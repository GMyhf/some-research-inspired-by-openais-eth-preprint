import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# A compact executable code for one incidence block

At each position the branch containing the current least position
comes before the branch omitting it. For equal-cardinality subsets this
is lexicographic order of the increasing lists of selected positions.
No subset list is created, and the out-of-range rule is explicit.
-/
namespace SharpETH.Compact

inductive ChoiceWord : ℕ → ℕ → Type
  | nil : ChoiceWord 0 0
  | take {n d : ℕ} : ChoiceWord n d → ChoiceWord (n+1) (d+1)
  | skip {n d : ℕ} : ChoiceWord n d → ChoiceWord (n+1) d

namespace ChoiceWord

def offset (n d : ℕ) : ℕ :=
  match d with
  | 0 => 0
  | d+1 => n.choose d

def rank : ChoiceWord n d → ℕ
  | .nil => 0
  | .take w => w.rank
  | @skip n d w => offset n d + w.rank

def unrank : (n d : ℕ) → ℕ → Option (ChoiceWord n d)
  | 0, 0, 0 => some .nil
  | 0, _, _ => none
  | n+1, 0, r => (unrank n 0 r).map .skip
  | n+1, d+1, r =>
      if r < n.choose d then (unrank n d r).map .take
      else (unrank n (d+1) (r - n.choose d)).map .skip

theorem rank_lt (w : ChoiceWord n d) : rank w < n.choose d := by
  induction w with
  | nil => decide
  | @take n d w ih =>
    rw [Nat.choose_succ_succ]
    exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)
  | @skip n d w ih =>
    cases d with
    | zero => simpa [rank, offset] using ih
    | succ d =>
      simpa only [rank, offset, Nat.choose_succ_succ] using
        Nat.add_lt_add_left ih (n.choose d)

theorem unrank_rank (w : ChoiceWord n d) :
    unrank n d w.rank = some w := by
  induction w with
  | nil => rfl
  | @take n d w ih =>
    simp only [rank, unrank, if_pos w.rank_lt, ih, Option.map_some]
  | @skip n d w ih =>
    cases d with
    | zero => simp only [rank, offset, zero_add, unrank, ih, Option.map_some]
    | succ d =>
      have h : ¬ n.choose d + w.rank < n.choose d := by omega
      simp only [rank, offset, unrank, if_neg h, Nat.add_sub_cancel_left, ih,
        Option.map_some]

theorem rank_of_unrank {n d r : ℕ} {w : ChoiceWord n d}
    (h : unrank n d r = some w) : rank w = r := by
  induction n generalizing d r with
  | zero =>
    cases d <;> cases r <;> simp only [unrank, Option.some.injEq, reduceCtorEq] at h
    rcases h with rfl
    rfl
  | succ n ih =>
    cases d with
    | zero =>
      rcases hw : unrank n 0 r with _ | v
      · simp [unrank, hw] at h
      · have he : skip v = w := by simpa [unrank, hw] using h
        subst w
        simpa [rank, offset] using ih hw
    | succ d =>
      by_cases hr : r < n.choose d
      · rcases hv : unrank n d r with _ | v
        · simp [unrank, hr, hv] at h
        · have he : take v = w := by simpa [unrank, hr, hv] using h
          subst w
          exact ih hv
      · rcases hv : unrank n (d+1) (r - n.choose d) with _ | v
        · simp [unrank, hr, hv] at h
        · have he : skip v = w := by simpa [unrank, hr, hv] using h
          subst w
          have hi := ih hv
          simp only [rank, offset, hi]
          omega

theorem unrank_isSome_iff (n d r : ℕ) :
    (unrank n d r).isSome = true ↔ r < n.choose d := by
  constructor
  · cases hu : unrank n d r with
    | none => simp
    | some w => simpa [rank_of_unrank hu] using w.rank_lt
  · intro hr
    induction n generalizing d r with
    | zero =>
      cases d with
      | zero =>
        have h0 : r = 0 := by simpa using hr
        simp [h0, unrank]
      | succ d => simp at hr
    | succ n ih =>
      cases d with
      | zero =>
        simp only [unrank, Option.isSome_map]
        exact ih _ _ (by simpa using hr)
      | succ d =>
        rw [Nat.choose_succ_succ] at hr
        change r < n.choose d + n.choose (d+1) at hr
        by_cases h : r < n.choose d
        · simpa only [unrank, if_pos h, Option.isSome_map] using ih d r h
        · have hh : r - n.choose d < n.choose (d+1) := by omega
          simpa only [unrank, if_neg h, Option.isSome_map] using ih _ _ hh

theorem unrank_none_iff (n d r : ℕ) :
    unrank n d r = none ↔ n.choose d ≤ r := by
  have h := unrank_isSome_iff n d r
  cases hu : unrank n d r <;> simp [hu] at h ⊢ <;> omega

/-- All machine-readable ranks fit in the prescribed binary block. -/
theorem rank_fits (w : ChoiceWord n d) :
    w.rank < 2 ^ Nat.clog 2 (n.choose d) :=
  w.rank_lt.trans_le (Nat.le_pow_clog (by decide) _)

/-- The extensional subset semantics of the compact code. -/
def bits : ChoiceWord n d → List Bool
  | .nil => []
  | .take w => true :: w.bits
  | .skip w => false :: w.bits

@[simp]
theorem bits_length (w : ChoiceWord n d) : w.bits.length = n := by
  induction w <;> simp_all [bits]

@[simp]
theorem bits_count_true (w : ChoiceWord n d) : w.bits.count true = d := by
  induction w <;> simp_all [bits]

/-- The bit-vector numeric code space has excess codes unless C is a power of two. -/
abbrev WireIndex (n d : ℕ) := Fin (2 ^ Nat.clog 2 (n.choose d))

def encodeWire (w : ChoiceWord n d) : WireIndex n d := ⟨w.rank, w.rank_fits⟩
def decodeWire (r : WireIndex n d) : Option (ChoiceWord n d) := unrank n d r.val

theorem decode_encode (w : ChoiceWord n d) : decodeWire (encodeWire w) = some w :=
  unrank_rank w

theorem encode_of_decode {r : WireIndex n d} {w : ChoiceWord n d}
    (h : decodeWire r = some w) : encodeWire w = r :=
  Fin.ext (rank_of_unrank h)

theorem invalid_wire_iff (r : WireIndex n d) :
    decodeWire r = none ↔ n.choose d ≤ r.val := unrank_none_iff n d r.val

/-- If there is only one legal support, the block has no Boolean
wires and the sole index zero decodes to that support. -/
theorem unique_wire {n d : ℕ} (h : n.choose d = 1) (r : WireIndex n d) :
    r.val = 0 ∧ ∃ w : ChoiceWord n d, decodeWire r = some w := by
  have hr : r.val < 1 := by
    simpa [WireIndex, h] using r.isLt
  refine ⟨by omega, ?_⟩
  have hs : (decodeWire r).isSome = true :=
    (unrank_isSome_iff n d r.val).mpr (hr.trans_le (Nat.le_of_eq h.symm))
  cases hd : decodeWire r with
  | none => simp [hd] at hs
  | some w => exact ⟨w,rfl⟩

end ChoiceWord

#print axioms ChoiceWord.decode_encode
#print axioms ChoiceWord.encode_of_decode
#print axioms ChoiceWord.invalid_wire_iff
#print axioms ChoiceWord.unique_wire
#print axioms ChoiceWord.rank_lt
#print axioms ChoiceWord.unrank_rank
#print axioms ChoiceWord.rank_of_unrank
#print axioms ChoiceWord.unrank_isSome_iff
#print axioms ChoiceWord.unrank_none_iff
#print axioms ChoiceWord.rank_fits
#print axioms ChoiceWord.bits_length
#print axioms ChoiceWord.bits_count_true
end SharpETH.Compact

