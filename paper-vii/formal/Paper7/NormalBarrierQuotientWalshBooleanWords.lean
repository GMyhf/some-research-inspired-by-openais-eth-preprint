import Paper7.NormalBarrierQuotientWalshLoadFile

/-! The stream loader writes exactly the modular integer encoding of
each Boolean sample, including the degree-zero, one-bit word. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader
open QuadraticVerifier FinitePrecision

theorem zeros (n : ℕ) : Interleave.tag false (List.replicate n false)=List.replicate n zeroDigit := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,Interleave.tag,ih,zeroDigit]

theorem boolean_word (k : ℕ) (b : Bool) :
    word_ k b = IntegerFile.entry_ (k+1) (if b then 1 else 0) := by
  cases b
  · have v := NativeBinary.encode_cast (k+1) 0
    simp only [Bool.false_eq_true,if_false,IntegerFile.entry_,Int.cast_zero]
    simp only [Nat.cast_zero] at v
    rw [v,BitStream.low,show (0:ℕ)/2=0 from rfl,NativeBinary.low_zero,Interleave.tag,zeros];rfl
  · have v := NativeBinary.encode_cast (k+1) 1
    simp only [if_true,IntegerFile.entry_,Int.cast_one]
    simp only [Nat.cast_one] at v
    rw [v,BitStream.low,show (1:ℕ)/2=0 from rfl,NativeBinary.low_zero,Interleave.tag,zeros];rfl

theorem indicator_file (h : X k → Bool) : encoded k ((cube k).map h) = IntegerFile.pack (k+1) (table [indicator h]) := by
  have spec (xs : List (X k)) : (xs.map h).flatMap (word_ k) =
      (xs.flatMap fun x => [indicator h x]).flatMap (IntegerFile.entry_ (k+1)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.flatMap_cons,List.singleton_append,boolean_word,ih,indicator]
  exact spec (cube k)

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader.indicator_file
