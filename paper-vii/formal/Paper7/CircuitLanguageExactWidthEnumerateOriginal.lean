import Paper7.CircuitLanguageExactWidthEnumerateMachine
import Paper7.CircuitLanguageExactWidthEnumerateRate
import Paper7.CircuitLanguageExactWidthNormalize

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
open ReductionLanguages WordSimulation.MultiTape

theorem original:∃D : Decider,∃K d f : ℕ,ReductionCalls.Subexponential (timing K d f) ∧
    ∀(w : ℕ) (c : CircuitEncoding.Circuit (Fin w)),let x:=Fields.word (CircuitEncoding.Code.write c)
      ExactWidth.Decision D x (∃y,c.eval y=true) (timing K d f x.1):=by
  obtain ⟨a,b,normalize⟩:=OrdinaryFile.normalized
  obtain ⟨M,k,h,solve⟩:=exhaustive
  let pre:=fun n : ℕ=>a*(n+1)^b
  let work:=fun n : ℕ=>k*(pre n+3)^h
  let fee:=fun n : ℕ=>pre n+1+work n
  have poly:PolyBound fee:=by
    let one:=PolyBound.constant 1
    let P:=(PolyBound.constant a).mul ((PolyBound.identity.add one).pow b)
    exact (P.add one).add ((PolyBound.constant k).mul ((P.add (PolyBound.constant 3)).pow h))
  obtain ⟨K,d,rate⟩:=poly
  refine ⟨call OrdinaryFile.normalize OrdinaryFile.result M,K,d,h,original_rate K d h,?_⟩
  intro w c
  let x:=Fields.word (CircuitEncoding.Code.write c)
  let u:=(OrdinaryFile.named c).length
  let z:=OrdinaryFile.listed c
  let E:=2^u
  have positive:0<E:=Nat.two_pow_pos _
  obtain ⟨print,length_⟩:=normalize c
  have path:=ExactWidth.through print (solve u (OrdinaryFile.compressed c)) (OrdinaryFile.decision c).symm
  have size_:z.1≤pre x.1:=length_
  have prep:pre x.1≤pre x.1*E:=Nat.le_mul_of_pos_right _ positive
  have few:2≤2*E:=Nat.le_mul_of_pos_right _ positive
  have base:z.1+E+2≤(pre x.1+3)*E:=by rw [Nat.add_mul];omega
  have price:k*(z.1+E+2)^h≤work x.1*E^h:=by
    apply (Nat.mul_le_mul_left k (Nat.pow_le_pow_left base h)).trans_eq
    rw [Nat.mul_pow];exact (Nat.mul_assoc ..).symm
  have first:pre x.1+1≤(pre x.1+1)*E^h:=Nat.le_mul_of_pos_right _ (pow_pos positive _)
  have both:=Nat.add_le_add first price;rw [←Nat.add_mul] at both
  have ucap:u≤ceilingInputs x.1:=OrdinaryFile.exponent c
  have power:E^h≤2^(h*ceilingInputs x.1):=by
    change (2^u)^h≤_;rw [←Nat.pow_mul,Nat.mul_comm u h]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ucap)
  obtain ⟨t,ht,complete⟩:=path
  exact ⟨t,(ht.trans both).trans (Nat.mul_le_mul (rate x.1) power),complete⟩

end Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust.original

