import Paper7.CircuitLanguageExactWidthSharpDecision
import Paper7.CircuitLanguageExactWidthNormalize
import Paper7.CircuitLanguageExactWidthEnumerateRate

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
open CircuitEncoding ReductionLanguages WordSimulation.MultiTape

set_option maxHeartbeats 2000000 in
theorem compact_decision:∃M : Decider,∃K d : ℕ,∀{w : ℕ} (c : Circuit (Fin w)),let xs:=Code.write c;let u:=(OrdinaryFile.named c).length
    ExactWidth.Decision M (Fields.word xs) (∃y,c.eval y=true) (2^u*(K*(xs.length+1)^d)):=by
  obtain ⟨A,b,prep⟩:=OrdinaryFile.normalized
  obtain ⟨D,F,h,decides⟩:=listed
  let P:=fun n : ℕ=>A*(n+1)^b
  let Q:=fun n : ℕ=>P n+1+F*(P n+1)^h
  let one:=PolyBound.constant 1
  have poly:PolyBound P:=(PolyBound.constant A).mul ((PolyBound.identity.add one).pow b)
  have all_:PolyBound Q:=(poly.add one).add ((PolyBound.constant F).mul ((poly.add one).pow h))
  obtain ⟨K,d,rate⟩:=all_
  refine ⟨call OrdinaryFile.normalize OrdinaryFile.result D,K,d,?_⟩;intro w c
  let n:=(Code.write c).length;let u:=(OrdinaryFile.named c).length;let E:=2^u
  let z:=ExplicitFile.word (OrdinaryFile.compressed c)
  obtain ⟨first,length_⟩:=prep c
  have len:z.length≤P n:=length_
  obtain ⟨t,ht,correct⟩:=ExactWidth.through first (decides (OrdinaryFile.compressed c)) (OrdinaryFile.decision c).symm
  change t≤P n+1+E*(F*(z.length+1)^h) at ht
  have base:P n+1≤E*(P n+1):=Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have price:=Nat.mul_le_mul_left E (Nat.mul_le_mul_left F (Nat.pow_le_pow_left (Nat.add_le_add_right len 1) h))
  have line:=Nat.add_le_add base price;rw [←Nat.mul_add] at line
  exact ⟨t,(ht.trans line).trans (Nat.mul_le_mul_left _ (rate n)),correct⟩

theorem compact_rate:∃M : Decider,∃K d : ℕ,ReductionCalls.Subexponential (Exhaust.timing K d 1) ∧
    ∀{w : ℕ} (c : Circuit (Fin w)),let x:=Fields.word (Code.write c)
    ExactWidth.Decision M x (∃y,c.eval y=true) (Exhaust.timing K d 1 x.1):=by
  obtain ⟨D,K,d,run_⟩:=compact_decision
  refine ⟨D,K,d,Exhaust.original_rate K d 1,?_⟩;intro w c
  obtain ⟨t,le,h⟩:=run_ c
  have power:=Nat.pow_le_pow_right (n:=2) (by decide) (OrdinaryFile.exponent c)
  refine ⟨t,le.trans ?_,h⟩
  change 2^(OrdinaryFile.named c).length*(K*((Code.write c).length+1)^d)≤K*((Code.write c).length+1)^d*2^(1*Exhaust.ceilingInputs (Code.write c).length)
  rw [Nat.one_mul,Nat.mul_comm (2^_)];exact Nat.mul_le_mul_left _ power

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.compact_rate

