import Paper7.CircuitLanguageBoundedDigit
import Paper7.CircuitEncodingFields
import Paper7.WordMultiTapeBinaryInput

/-! Numeral semantics of the credit-limited physical digit instruction.
Overflow remains observable after all following digits, and accepted
fields agree with the actual serialized big-endian number. -/
namespace Paper7.CircuitLanguages.Preparation.Bounded
open Relativized

structure Acc where
  value : ℕ
  credit : ℕ
  errors : ℕ

def add (u : Acc) (b : Bool) : Acc :=
  ⟨u.value+min (u.value+b.toNat) u.credit,u.credit-(u.value+b.toNat),u.errors+(u.value+b.toNat-u.credit)⟩

def represents (cap n : ℕ) (u : Acc) : Prop :=
  u.value=min n cap ∧ u.credit=cap-u.value ∧ (u.errors=0↔n≤cap)

theorem append (cap n : ℕ) (u : Acc) (b : Bool) (ok : represents cap n u) :
    represents cap (2*n+b.toNat) (add u b) := by
  rcases u with ⟨v,r,e⟩
  dsimp [represents] at ok
  dsimp [represents,add]
  omega

def start (cap : ℕ) : Acc := ⟨0,cap,0⟩

theorem initial (cap : ℕ) : represents cap 0 (start cap) := by simp [start,represents]

def value (w : Word) (n : ℕ) := w.foldl (fun v b => 2*v+b.toNat) n

theorem compute (w : Word) (cap n : ℕ) (u : Acc) (ok : represents cap n u) :
    represents cap (value w n) (w.foldl add u) := by
  induction w generalizing n u with
  | nil => exact ok
  | cons b bs ih => exact ih _ _ (append _ _ _ _ ok)

theorem shifted (w : Word) (n : ℕ) :
    value w n=n*2^w.length+FiniteThreshold.number w.get := by
  induction w generalizing n with
  | nil => simp [value,FiniteThreshold.number]
  | cons b w ih =>
    rw [show value (b::w) n=value w (2*n+b.toNat) from rfl,ih]
    change _=n*2^(w.length+1)+((if b then 2^w.length else 0)+FiniteThreshold.number w.get)
    rw [Nat.pow_succ]
    cases b <;> simp <;> ring

theorem decoded (w : Word) (cap : ℕ) :
    represents cap (FiniteThreshold.number w.get) (w.foldl add (start cap)) := by
  simpa [shifted] using compute w cap 0 _ (initial cap)

end Paper7.CircuitLanguages.Preparation.Bounded
#print axioms Paper7.CircuitLanguages.Preparation.Bounded.decoded
