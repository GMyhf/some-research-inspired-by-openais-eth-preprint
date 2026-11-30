import Paper7.WordMultiTapeMachine
import PeakWriterArithmetic

/-! Native wrapper candidate. Exact frozen movement/write semantics,
not a claim that every legal program uses a fresh dense writer. -/
namespace CP131.PeakWriter
open Paper7.WordSimulation.MultiTape
variable {q k B : Nat}

theorem unchanged_right_inclusive (M : Machine q k B) (C : Config q k B)
    (t : Nat) (i : Fin k) (z : Int) (track : Fin B)
    (far : C.head i + (t : Int) ≤ z) :
    (run M C t).tape i z track = C.tape i z track := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hr := (reach M C t i).2
    have diff : z ≠ (run M C t).head i := by omega
    change (if z = (run M C t).head i then _ else (run M C t).tape i z track) = _
    rw [if_neg diff]
    exact ih (by omega)

theorem native_clock_of_blank_binary_write
    (M : Machine q k B) (C : Config q k B)
    (i : Fin k) (track : Fin B) (base : Int)
    (a numerator quotient width t T : Nat)
    (peak : 2^T ≤ a+1) (equation : numerator = 2^a * quotient)
    (nonzero : quotient ≠ 0) (fits : numerator < 2^width)
    (origin : C.head i ≤ base)
    (blank : ∀ j : Nat, j < width → C.tape i (base + (j : Int)) track = false)
    (encoding : ∀ j : Nat, j < width →
      (run M C t).tape i (base + (j : Int)) track = numerator.testBit j) :
    2^T ≤ t :=
  clock_of_blank_binary_write _ _ _ _ _ _ _ _ _ _ peak equation nonzero fits origin
    (fun z far => unchanged_right_inclusive M C t i z track far) blank encoding

#print axioms unchanged_right_inclusive
#print axioms native_clock_of_blank_binary_write
end CP131.PeakWriter
