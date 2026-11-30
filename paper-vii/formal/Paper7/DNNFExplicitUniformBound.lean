import Paper7.DNNFExplicitGeneratorMachine

set_option exponentiation.threshold 1024

namespace Paper7.DNNF.Explicit.Generation
open WordSimulation.MultiTape

theorem clock_polynomial (N : ℕ) :
    N.size*(4*N+3)+1024*(N+1)^4+5≤1033*(N+1)^4 := by
  have size:N.size≤N:=Nat.size_le.mpr Nat.lt_two_pow_self
  have mul:=Nat.mul_le_mul_right (4*N+3) size
  nlinarith [Nat.zero_le (N^3),Nat.zero_le (N^4)]

/-- One fixed finite transition table, with no modulus in its definition. -/
theorem uniform (N : ℕ) :
    ∃t,t≤1033*(N+1)^4 ∧
      machine.table[code (read (run machine (initial (BinaryLoader.binary N)) t))]=none ∧
      ∀z h,(run machine (initial (BinaryLoader.binary N)) t).tape 13 z h=
        CounterBank.digits (Streaming.sym none (CounterBank.graphCode N) z) h := by
  obtain ⟨t,bound,actual,stopped,printed⟩:=binary_run N
  refine ⟨t,bound.trans (clock_polynomial N),?_,?_⟩
  · simpa only [actual] using stopped
  · simpa only [actual] using printed

#print axioms uniform
end Paper7.DNNF.Explicit.Generation
