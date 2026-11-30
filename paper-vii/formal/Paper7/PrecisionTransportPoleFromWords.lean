import Paper7.PrecisionTransportSignedValuation
import Paper7.NativePublicNumberArithmetic
import Paper7.NativeDfsFileSplit

/-! Split the public numerator and denominator at the width obtained
from their own common file. Two initial-zero scans and unary subtraction
give the exact pole for every emitted signed pair. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.FirstBit
open NativeDfsControl NativeDfsControl.Files NativeBinary FinitePrecision
attribute [local irreducible] Prints
theorem pair_pole {α:Type} (src:α→Files.Word) (w:α→ℕ) (x y:α→ℤ) (ny:∀i,y i≠0)
    (fit:∀i,(x i).natAbs<2^w i ∧ (y i).natAbs<2^w i)
    (words:Prints src (fun i=>encode (w i) (x i:FinitePrecision.Word (w i))++encode (w i) (y i:FinitePrecision.Word (w i)))):
    Prints src (fun i=>tally (evaluatedPole (w i) (x i) (y i))):=by
  let X:=fun i=>encode (w i) (x i:FinitePrecision.Word (w i));let Y:=fun i=>encode (w i) (y i:FinitePrecision.Word (w i))
  have len:Prints src (fun i=>tally (2*w i)):=words.length_.congr (by intro i;rw [List.length_append,encode_length,encode_length,two_mul])
  have half:=NativePublicNumbers.quotient_from src (fun i=>2*w i) (fun _=>2) (fun _=>by exact (by decide:0<2)) len (constant _ (tally 2))
  have W:Prints src (fun i=>tally (w i)):=half.congr (by intro i;rw [Nat.mul_div_cancel_left _ (by decide:0<2)])
  have pieces:Prints src (fun i=>Files.pair (X i) (Y i)):=(W.both words).then_ (splitAt_ X Y (fun i=>tally (w i)) (by intro i;change (List.replicate (w i) true).length=(encode (w i) (x i:FinitePrecision.Word (w i))).length;rw [List.length_replicate,encode_length]))
  have low:=pieces.first.then_ (physical X);have high:=pieces.second.then_ (physical Y)
  apply (NativePublicNumbers.sub src _ _ high low).congr;intro i;apply congrArg tally
  rw [show index_ (Y i)=scan (w i) (y i).natAbs from actual_order _ _ (ny i) (fit i).2]
  by_cases empty:x i=0
  · rw [evaluatedPole,if_pos empty,show X i=encode (w i) (0:FinitePrecision.Word (w i)) from by simp only [X,empty,Int.cast_zero],zero_]
    rw [←actual_order _ _ (ny i) (fit i).2]
    exact Nat.sub_eq_zero_of_le (((record _).1).trans_eq (encode_length _))
  · rw [evaluatedPole,if_neg empty,show index_ (X i)=_ from actual_order _ _ empty (fit i).1]
end Paper7.NativeRow.PublicFile.FirstBit
#print axioms Paper7.NativeRow.PublicFile.FirstBit.pair_pole
