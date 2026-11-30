import Paper7.NativeArithmeticQueryDescription
import Paper7.NativeFamilyQueryCertificate

/-! The source weight dimensions are the only generator parameters.
Every gate and every source reference of the whole clocked query is
printed in the same measured ordinary-machine run. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace Paper7.NativeArithmeticFile.Threshold.Query
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def writer (C e : ℕ):=FamilyTableau.writer verifier parameters inputTerm supportTerm (clockTerm C e) resultTerm
def compiler (C e : ℕ):=FamilyTableau.compiler verifier parameters inputTerm supportTerm (clockTerm C e) resultTerm
def compilerInput (C e w n g N : ℕ):=
  FamilyTableau.compilerInput verifier parameters inputTerm supportTerm (clockTerm C e) resultTerm (values w n g N)

theorem printed (C e : ℕ) :
    ∃A d : ℕ,∀(w n g N : ℕ), n+w≤N → g≤N →
      ∃t,t≤A*(N+1)^d ∧
      FamilyTableau.Produced verifier parameters inputTerm supportTerm (clockTerm C e) resultTerm (values w n g N) t := by
  obtain ⟨A,d,works⟩:=FamilyTableau.produced verifier parameters inputTerm supportTerm (clockTerm C e) resultTerm
  refine ⟨A,d,?_⟩
  intro w n g N hn hg
  exact works (values w n g N) N (values_bound w n g N hn hg)

theorem length_bound (C e : ℕ) : ∃A d : ℕ,∀(w n g N : ℕ),n+w≤N → g≤N →
    (description C e w n g N).write.length≤A*(N+1)^d := by
  obtain ⟨A,d,works⟩:=printed C e
  refine ⟨A,d,?_⟩
  intro w n g N hn hg
  obtain ⟨t,ht,actual⟩:=works w n g N hn hg
  exact (FamilyTableau.produced_length verifier parameters inputTerm supportTerm (clockTerm C e) resultTerm (values w n g N) t actual).trans ht

#print axioms printed
end Paper7.NativeArithmeticFile.Threshold.Query
