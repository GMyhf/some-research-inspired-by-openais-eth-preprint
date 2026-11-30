import NativePeakWriter
import ZeroPruning

/-! Join the retained, tagged nonzero event to one physical run.
The actual execution theorem for a receiver must discharge `realize`;
the typed expression alone does not define that physical execution. -/
namespace CP131.PeakWriter
open CP131.PeakTrace CP131.PeakTrace.ZeroPruning
open Paper7.WordSimulation.MultiTape
variable {q k B : Nat}

structure Materialized (M : Machine q k B) (C : Config q k B)
    (steps a : Nat) where
  tapeIndex : Fin k
  track : Fin B
  base : Int
  width : Nat
  time : Nat
  numerator : Nat
  quotient : Nat
  inRun : time ≤ steps
  exact_ : numerator = 2^a * quotient
  nonzero : quotient ≠ 0
  fits : numerator < 2^width
  origin : C.head tapeIndex ≤ base
  blank : ∀ j : Nat, j < width → C.tape tapeIndex (base + (j : Int)) track = false
  encoded : ∀ j : Nat, j < width →
    (run M C time).tape tapeIndex (base + (j : Int)) track = numerator.testBit j

theorem Materialized.clock {M : Machine q k B} {C : Config q k B}
    {steps a T : Nat} (w : Materialized M C steps a) (bound : 2^T ≤ a+1) :
    2^T ≤ steps :=
  (native_clock_of_blank_binary_write M C w.tapeIndex w.track w.base a w.numerator
    w.quotient w.width w.time T bound w.exact_ w.nonzero w.fits w.origin w.blank
    w.encoded).trans w.inRun

theorem retained_native_peak
    {J X : Type} (S : WordSystem) (all : List J)
    (depth width : J → Nat) (val : ∀ j, X → S.Word (width j))
    (original : ∀ j, Expr S (depth j) (width j) (val j))
    (T : Nat) (pos : 0<T)
    (capacity :
      ∀ p : ∀ j, Expr S (depth j) (width j) (val j),
        (∀ j, (p j).length ≤ (original j).length) →
        ∃ j : J, ∃ a ∈ List.replicate (depth j)
          (indexedPeak all (fun j => (p j).events.map Event.exponent)), 2^T≤a+1)
    (M : Machine q k B) (boot : X → Config q k B) (steps : X → Nat)
    (Executes : X → J → Event → Nat → Nat → Prop)
    (realize : ∀ j ∈ all, ∀ e ∈ (original j).events, (original j).Witness e →
      ∃ x, ∃ f : Materialized M (boot x) (steps x) e.exponent,
        Executes x j e f.numerator f.quotient) :
    ∃ x j e, ∃ f : Materialized M (boot x) (steps x) e.exponent,
      Executes x j e f.numerator f.quotient ∧ j ∈ all ∧ e ∈ (original j).events ∧
      2^T≤e.exponent+1 ∧ 2^T≤steps x := by
  obtain ⟨j,jm,e,em,w,huge⟩ := Expr.pruned_family_peak S all depth width val original T pos capacity
  obtain ⟨x,materialized,runEvent⟩ := realize j jm e em w
  exact ⟨x,j,e,materialized,runEvent,jm,em,huge,materialized.clock huge⟩

#print axioms Materialized.clock
#print axioms retained_native_peak
end CP131.PeakWriter
