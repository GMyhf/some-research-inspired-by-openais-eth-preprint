import Paper7.CircuitFeedbackSuccessor
import Paper7.CircuitBlocksBoundaryOrdinals

namespace Paper7.CircuitBlocks.Feedback.Successor
open CircuitLanguages.Relativized

def bit (xs:List Bool) (i:ℕ):Bool:=xs[i]?.getD false
theorem bit_zero (b:Bool) (xs:List Bool):bit (b::xs) 0=b:=rfl
theorem bit_succ (b:Bool) (xs:List Bool) (j:ℕ):bit (b::xs) (j+1)=bit xs j:=rfl

theorem count_cons (b:Bool) (xs:List Bool) (t:ℕ):
    CompactRank.count (bit (b::xs)) (t+1)=b.toNat+CompactRank.count (bit xs) t:=by
  induction t with
  | zero=>simp only [CompactRank.count,bit_zero,Nat.zero_add,Nat.add_zero]
  | succ t ih=>rw [CompactRank.count,ih,bit_succ,CompactRank.count,Nat.add_assoc]

def viable (k:ℕ) (xs:List Bool) (i:ℕ):Bool:=!bit xs i && decide (CompactRank.count (bit xs) i<k)
theorem viable_zero (k:ℕ) (b:Bool) (xs:List Bool):viable k (b::xs) 0=(!b && decide (0<k)):=rfl
theorem viable_succ (k:ℕ) (b:Bool) (xs:List Bool) (j:ℕ):
    viable k (b::xs) (j+1)=viable (k-b.toNat) xs j:=by
  simp only [viable,bit_succ,count_cons]
  have e:(b.toNat+CompactRank.count (bit xs) j<k)↔(CompactRank.count (bit xs) j<k-b.toNat):=by omega
  simp only [e]

def from_ (k:ℕ) (xs:List Bool) (a:ℕ):Bool:=
  (List.range xs.length).any (fun i=>decide (a ≤ i) && viable k xs i)

theorem from_iff (k:ℕ) (xs:List Bool) (a:ℕ):
    from_ k xs a=true ↔ ∃i<xs.length,a ≤ i ∧ viable k xs i=true:=by
  simp [from_,List.any_eq_true]

theorem from_succ (k:ℕ) (b:Bool) (xs:List Bool) (j:ℕ):
    from_ k (b::xs) (j+1)=from_ (k-b.toNat) xs j:=by
  apply Bool.eq_iff_iff.mpr
  rw [from_iff,from_iff,List.length_cons]
  constructor
  · rintro ⟨i,lt,lo,yes⟩;cases i with
    | zero=>omega
    | succ i=>exact ⟨i,by omega,by omega,(viable_succ k b xs i).symm ▸ yes⟩
  · rintro ⟨i,lt,lo,yes⟩;exact ⟨i+1,by omega,by omega,(viable_succ k b xs i) ▸ yes⟩

theorem from_zero (k:ℕ) (b:Bool) (xs:List Bool):from_ k (b::xs) 0=(from_ (k-b.toNat) xs 0 || viable k (b::xs) 0):=by
  apply Bool.eq_iff_iff.mpr
  rw [from_iff,Bool.or_eq_true,from_iff,List.length_cons]
  constructor
  · rintro ⟨i,hi,_,yes⟩;cases i with
    | zero=>exact Or.inr yes
    | succ i=>exact Or.inl ⟨i,by omega,Nat.zero_le _,(viable_succ k b xs i).symm ▸ yes⟩
  · rintro (⟨i,hi,_,yes⟩|yes)
    · exact ⟨i+1,by omega,Nat.zero_le _,(viable_succ k b xs i) ▸ yes⟩
    · exact ⟨0,Nat.zero_lt_succ _,le_rfl,yes⟩

theorem moves (k:ℕ) (xs:List Bool):(move k xs).1=from_ k xs 0:=by
  induction xs generalizing k with
  | nil=>rfl
  | cons b bs ih=>rw [from_zero];change (_ || _) = (_ || _);rw [←ih];rfl

theorem moved_bit (k:ℕ) (xs:List Bool) (i:ℕ) (hi:i<xs.length):
    bit (move k xs).2 i=(if from_ k xs (i+1) then bit xs i else viable k xs i):=by
  induction xs generalizing k i with
  | nil=>simp at hi
  | cons b bs ih=>
    cases i with
    | zero=>simp only [move,bit_zero,from_succ,moves,viable_zero]
    | succ i=>
      change bit (move (k-b.toNat) bs).2 i=_
      rw [from_succ,bit_succ,viable_succ];exact ih _ i (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi)

end Paper7.CircuitBlocks.Feedback.Successor
#print axioms Paper7.CircuitBlocks.Feedback.Successor.moved_bit
#print axioms Paper7.CircuitBlocks.Feedback.Successor.moves

