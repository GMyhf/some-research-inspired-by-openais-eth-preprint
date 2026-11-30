import RankedBinaryWalsh
import BinaryLocalCharge

namespace ETHSharpOuter.BinaryWalsh
open ETHSharpOuter.ETHSharpWalsh.Cayley ETHSharpOuter.ETHSharpWalsh.WalshExistence
open ETHSharpOuter.BinaryLocal

def characterAt (r j : ℕ) : Cube r := fun k => bitF2 (wordAt r j k)

theorem characterAt_surjective (r : ℕ) (a : Cube r) :
    ∃ j < 2^r, characterAt r j = a := by
  obtain ⟨j,hj,h⟩ := wordAt_surjective r (fun k => bitF2.symm (a k))
  refine ⟨j,hj,?_⟩
  unfold characterAt
  rw [h]
  exact funext (fun k => bitF2.apply_symm_apply _)

def badCharacter (r D q rank j : ℕ) : Bool :=
  let a := characterAt r j
  decide (a ≠ 0 ∧ (D : ℤ) < (q : ℤ) * |walshInt (shiftAt r D rank) a|)

def goodStream (r D q rank : ℕ) : Bool :=
  (rankedFind (badCharacter r D q rank) (2^r) 0).isNone

theorem goodStream_spec (r D q rank : ℕ) :
    goodStream r D q rank = true ↔ Good q (shiftAt r D rank) := by
  unfold goodStream
  rw [Option.isNone_iff_eq_none,ranked_none_iff]
  constructor
  · intro no a ha
    obtain ⟨j,hj,e⟩ := characterAt_surjective r a
    have hv := no j (Nat.zero_le _) (by simpa using hj)
    simpa [badCharacter,e,ha] using hv
  · intro ok j _ _
    by_cases h : characterAt r j = 0
    · simp [badCharacter,h]
    · have b := ok (characterAt r j) h
      simpa [badCharacter,h] using b

def rankedShiftStream (r D q : ℕ) : Option ℕ :=
  rankedFind (goodStream r D q) (2^(D*r)) 0

theorem rankedShiftStream_refine (r D q : ℕ) : rankedShiftStream r D q = rankedShift r D q := by
  unfold rankedShiftStream rankedShift
  congr 1
  funext i
  by_cases h : Good q (shiftAt r D i)
  · simp [(goodStream_spec r D q i).mpr h,h]
  · have hn : goodStream r D q i = false := by
      cases b : goodStream r D q i
      · rfl
      · exact (h ((goodStream_spec r D q i).mp b)).elim
    simp [hn,h]

theorem nested_character_charge (r D q : ℕ) (ranks : List ℕ)
    (h : ranks.length ≤ 2^(D*r)) :
    (ranks.map (fun j => (rankedCharged (badCharacter r D q j) (2^r) 0).2)).sum ≤ 2^(D*r+r) := by
  have go (ls : List ℕ) :
      (ls.map (fun j => (rankedCharged (badCharacter r D q j) (2^r) 0).2)).sum ≤ ls.length*2^r := by
    induction ls with
    | nil => simp
    | cons j js ih =>
      simpa [Nat.add_mul,Nat.mul_comm,Nat.add_comm] using
        Nat.add_le_add (rankedCharged_refine (badCharacter r D q j) (2^r) 0).2 ih
  rw [pow_add]
  exact (go ranks).trans (Nat.mul_le_mul_right _ h)
#print axioms characterAt_surjective
#print axioms goodStream_spec
#print axioms rankedShiftStream_refine
#print axioms nested_character_charge
end ETHSharpOuter.BinaryWalsh
