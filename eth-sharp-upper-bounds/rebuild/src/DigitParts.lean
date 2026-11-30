import AffineTestSender

namespace SharpETH.GeneralSender.Radix
open Paper7 NativeDfsControl Files
open Paper7.CircuitLanguages
open Paper7.ReductionLanguages (Decider)
open NativeDfsLeaf.MaskFile (takeBit mask)

structure PhysicalDigit where
  w : Nat
  value : Nat

def PhysicalDigit.bit (s : PhysicalDigit) : Bool := decide (s.value%2=1)
def PhysicalDigit.index (s : PhysicalDigit) := mask s.w (s.value/2)
def PhysicalDigit.raw (s : PhysicalDigit) := mask (s.w+1) s.value
def PhysicalDigit.out (s : PhysicalDigit) := pair [s.bit] s.index

theorem parts (s : PhysicalDigit) : s.raw = s.bit :: s.index := rfl

theorem split_digit : Prints PhysicalDigit.raw PhysicalDigit.out := by
  have p : Prints (fun s : PhysicalDigit=>s.bit::s.index) PhysicalDigit.out :=
    (takeBit PhysicalDigit.bit PhysicalDigit.index).both
      (dropOne PhysicalDigit.bit PhysicalDigit.index)
  exact p

theorem split_digit_run :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ C e : Nat, ∀ s : PhysicalDigit,
      ∃ t ≤ C*(s.raw.length+1)^e,
        FileCall.Returns D o (Fields.word s.raw) (Fields.word s.out) t
          (C*(s.raw.length+1)^e) := by
  obtain ⟨D,o,C,e,h⟩ := split_digit.returns
  refine ⟨D,o,C,e,?_⟩
  intro s
  obtain ⟨t,ht,run_⟩ := h s
  exact ⟨t,ht,space_mono run_ ht⟩

#print axioms parts
#print axioms split_digit_run
end SharpETH.GeneralSender.Radix
