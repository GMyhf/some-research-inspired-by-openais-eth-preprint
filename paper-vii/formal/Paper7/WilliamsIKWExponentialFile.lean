import Paper7.WilliamsIKWUniversal

noncomputable section
namespace Paper7.WilliamsIKW
open WilliamsHierarchy NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem exp_fee (h P:ℕ→ℕ) (clock:PolyBound h) (cost:PolyBound P):
    ∃A d:ℕ,∀n:ℕ,P (n+2^h n)≤2^(A*(n+1)^d):=by
  obtain ⟨K,e,H⟩:=clock;obtain ⟨B,b,W⟩:=cost
  obtain ⟨S,cap⟩:=exponentialCap B b 0 0
  refine ⟨S*(K+2),e+1,?_⟩;intro n
  let m:=n+K*(n+1)^e
  have le:n≤m:=Nat.le_add_right ..
  have power:(n+1)^e≤(n+1)^(e+1):=Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
  have linear:n+1≤(n+1)^(e+1):=by rw [pow_succ];exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _)
  have hm:m+1≤(K+2)*(n+1)^(e+1):=by
    dsimp only [m];rw [Nat.add_mul];nlinarith only [linear,Nat.mul_le_mul_left K power]
  have hh:h n≤m+1:=(H n).trans ((Nat.le_add_left ..).trans (Nat.le_succ m))
  have bfit:=Nat.add_le_add le (Nat.pow_le_pow_right Nat.zero_lt_two hh)
  have first:= (W (n+2^h n)).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right bfit 1) b))
  have big:=cap m
  have top:B*(m+2^(m+1)+1)^b≤2^(S*(m+1)):=by omega
  exact first.trans (top.trans (Nat.pow_le_pow_right Nat.zero_lt_two ((Nat.mul_le_mul_left S hm).trans_eq (Nat.mul_assoc ..).symm)))
theorem exp_after {h:ℕ→ℕ} (clock:PolyBound h) (src:Word→Word)
    (prep:WorkTape.Priced (fun s:Word=>s.length+2^h s.length) (id:Word→Word) src)
    (V:ReductionLanguages.Verifier):EXP (fun x:Input=>Accepts V.decider (Fields.word (src (Fields.bits x)))):=by
  let bill:=fun n:ℕ=>n+2^h n
  obtain ⟨D,o,A,e,go⟩:=prep
  let P:=fun z:ℕ=>A*(z+1)^e+1+V.coefficient*(z+A*(z+1)^e+1)^V.degree
  have pc:PolyBound P:=by
    unfold P
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨B,d,pay⟩:=exp_fee h P clock pc
  refine ⟨B,d,call D o V.decider,?_⟩;intro x
  let w:=Fields.bits x;let y:=src w;let n:=x.1
  have size_:w.length=n:=List.length_ofFn
  obtain ⟨t,ht,ret⟩:=go w
  have len:y.length≤w.length+t:=returned_length ret
  have work:t≤A*(bill n+1)^e:=by change t≤A*(w.length+2^h w.length+1)^e at ht;rw [size_] at ht;exact ht
  have zero:n≤bill n:=Nat.le_add_right ..
  have front:FileCall.Returns D o x (Fields.word y) t _:=Fields.word_bits x ▸ ret
  obtain ⟨u,hu,halt,answer⟩:=accepts_clock V.decider _ V.halts (Fields.word y)
  obtain ⟨v,hv,stop,val⟩:=called D o V.decider x y t u front.1 front.2.1 front.2.2.1 halt
  refine ⟨v,?_,stop,(congrArg (·=true) val).to_iff.trans answer⟩
  change u≤V.coefficient*(y.length+1)^V.degree at hu
  rw [size_] at len
  have ub:=hu.trans (Nat.mul_le_mul_left V.coefficient (Nat.pow_le_pow_left
    (Nat.add_le_add_right (len.trans (Nat.add_le_add zero work)) 1) V.degree))
  have kernel:v≤P (bill n):=by dsimp only [P];omega
  exact kernel.trans (pay n)
end Paper7.WilliamsIKW
#print axioms Paper7.WilliamsIKW.exp_after
