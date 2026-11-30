import Paper7.QuantumGateRate

/-! The physical local program, recursive D1 implementation and outer
prime-file adapter execute successively on the original circuit request.
The exponential toll is applied to elapsed steps only. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open NativeDfsControl NativeDfsControl.Files NativeDfsActive QuantumCircuit
open QuantumKernelRequest QuantumKernelPrime CircuitBlocks.Boundary.Monomial
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem prime_at_gate_rate (s:Bool):∃Z:Decider,∃out:Fin Z.k,∃C e K:ℕ,∀(j:Job) (_:j.modulus.Prime),
    let P:=C*((primeSource s j).length+1)^e
    ∃t≤toll K (doubles j.i.gs)*P,FileCall.Returns Z out (Fields.word (primeSource s j))
      (Fields.word (Batch.littleReply (weights s j.i) j.modulus)) t P:=by
  obtain ⟨D,d,A,a,local_⟩:=actual_valid s
  obtain ⟨M,m,J,k,K,step⟩:=History.timed D d 1 1
  obtain ⟨Z,o,B,b,forward_⟩:=prime_forward s M m
  obtain ⟨F,f,loaded⟩:=(prime_root s).size_bound
  let S:=fun n=>F*(n+1)^f
  let src:=fun n=>B*(n+1)^b+1
  let base_:=fun n=>J*(S n+1)^k
  let localFee:=fun n=>A*(S n+1)^a
  have fee:PolyBound (fun n=>src n+base_ n*(localFee n+1)+4096*localFee n):=by
    unfold src base_ localFee S
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=fee;refine ⟨Z,o,C,e,K,?_⟩;intro j prime
  let h:=problem s j;let n:=(primeSource s j).length;let O:=toll K (doubles j.i.gs);let P:=C*(n+1)^e
  let L:=A*(h.source.length+1)^a;let R:=J*(h.source.length+1)^k
  have sz:h.source.length≤S n:=loaded j
  have small:L≤localFee n:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right sz 1) a)
  have inside:R≤base_ n:=Nat.mul_le_mul_left J (Nat.pow_le_pow_left (Nat.add_le_add_right sz 1) k)
  have cap:h.g.p≤1*(h.g.s+1):=by
    change edges s j.i+1≤1*(max 4 (edges s j.i)+1);rw [Nat.one_mul];exact Nat.add_le_add_right (le_max_right ..) 1
  obtain ⟨v,ct,ret⟩:=step h L L (physically_bounded s j) cap (local_ j prime)
  obtain ⟨t,ht,done_⟩:=forward_ j prime v (R+4096*L) ret
  have gain:Rate.gain K h.g.s h.g.delta≤(O:ℝ):=gate_gain K s j.i
  have fact:(v:ℝ)≤(R:ℝ)*(L+1:ℕ)*(O:ℝ):=ct.trans (mul_le_mul_of_nonneg_left gain (by positivity))
  have vbound:v≤O*(R*(L+1)):=by rw [Nat.mul_comm];exact_mod_cast fact
  have large:0<O:=toll_positive .. 
  have shell:src n≤O*(src n):=Nat.le_mul_of_pos_left _ large
  have num: R*(L+1)≤base_ n*(localFee n+1):=Nat.mul_le_mul inside (Nat.add_le_add_right small 1)
  have add:src n+base_ n*(localFee n+1)≤P:=(Nat.le_add_right ..).trans (pay n)
  have time:t≤O*(src n+base_ n*(localFee n+1)):=by
    rw [Nat.mul_add];exact ht.trans (Nat.add_le_add shell (vbound.trans (Nat.mul_le_mul_left O num)))
  refine ⟨t,time.trans (Nat.mul_le_mul_left O add),space_mono done_ ?_⟩
  have one:base_ n≤base_ n*(localFee n+1):=Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have work:=Nat.mul_le_mul_left 4096 small;have sum_:=pay n
  change src n+base_ n*(localFee n+1)+4096*localFee n≤P at sum_
  change max (B*(n+1)^b) (R+4096*L)≤P;change B*(n+1)^b+1≤O*src n at shell
  dsimp only [src] at sum_;omega
#print axioms prime_at_gate_rate
end Paper7.QuantumPrimeRoot
end
