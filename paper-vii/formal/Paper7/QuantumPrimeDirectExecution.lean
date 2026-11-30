import Paper7.QuantumPrimePortMachine
import Paper7.NativeDfsFileForward

/-! A concrete ordinary machine contracts either original circuit graph
using the direct root routine. Replacing this root by the D1 recursion
uses the same local program and the same answer, with its sharper cost. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open NativeDfsControl NativeDfsControl.Files NativeDfsActive
open QuantumKernelRequest QuantumKernelPrime CircuitBlocks.Boundary.Monomial
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem prime_forward (s:Bool) (D:Decider) (o:Fin D.k):∃Z:Decider,∃out:Fin Z.k,∃A e:ℕ,
    ∀(j:Job) (_:j.modulus.Prime) (t W:ℕ),
      FileCall.Returns D o (Fields.word (problem s j).source) (Fields.word (problem s j).answer) t W →
      let P:=A*((primeSource s j).length+1)^e
      ∃u≤P+1+t,FileCall.Returns Z out (Fields.word (primeSource s j))
        (Fields.word (Batch.littleReply (weights s j.i) j.modulus)) u (max P W):=by
  obtain ⟨Z,out,A,e,run_⟩:=Files.forward ((recovered s).then_ (printed s)) D o
  refine ⟨Z,out,A,e,?_⟩
  intro j prime t W ret
  rw [actual_reply s j prime] at ret
  exact run_ j _ t W ret

theorem prime_physical (s:Bool):∃Z:Decider,∃out:Fin Z.k,∃C e:ℕ,∀(j:Job) (_:j.modulus.Prime),
    let P:=C*((primeSource s j).length+1)^e
    ∃u≤(2^(edges s j.i)+1)*P,FileCall.Returns Z out (Fields.word (primeSource s j))
      (Fields.word (Batch.littleReply (weights s j.i) j.modulus)) u P:=by
  obtain ⟨D,d,A,a,local_⟩:=actual_valid s
  obtain ⟨M,m,J,k,root_⟩:=Direct.ordinary D d
  obtain ⟨Z,o,B,b,forward_⟩:=prime_forward s M m
  obtain ⟨G,g,sizes⟩:=(prime_root s).size_bound
  have complexity:PolyBound (fun n=>B*(n+1)^b+1+J*(G*(n+1)^g+1)^k+
      784*(2*(G*(n+1)^g)+1)*(A*(G*(n+1)^g+1)^a)+256*(A*(G*(n+1)^g+1)^a)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,bill⟩:=complexity
  refine ⟨Z,o,C,e,?_⟩
  intro j prime
  let h:=problem s j;let n:=(primeSource s j).length;let S:=G*(n+1)^g
  let L:=A*(h.source.length+1)^a;let R:=J*(h.source.length+1)^k
  let F:=B*(n+1)^b;let O:=2^h.g.E+1;let P:=C*(n+1)^e
  have len:h.source.length≤S:=sizes j
  have lc:L≤A*(S+1)^a:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right len 1) a)
  have rc:R≤J*(S+1)^k:=Nat.mul_le_mul_left J (Nat.pow_le_pow_left (Nat.add_le_add_right len 1) k)
  have l:h.g.V≤h.source.length:=Direct.OriginalGraph.field_size _ 1
  have r:h.g.H≤h.source.length:=Direct.OriginalGraph.field_size _ 2
  have v:h.g.V+h.g.H+1≤2*S+1:=by omega
  have mul:=Nat.mul_le_mul (Nat.mul_le_mul_left 784 v) lc
  have budget:=bill n
  change F+1+J*(S+1)^k+784*(2*S+1)*(A*(S+1)^a)+256*(A*(S+1)^a)≤P at budget
  have pay:F+1+R+784*(h.g.V+h.g.H+1)*L≤P:=by omega
  obtain ⟨u,time,real⟩:=root_ h L L (local_ j prime)
  obtain ⟨t,cost,done_⟩:=forward_ j prime u (R+256*L) real
  change u≤O*(R+784*(h.g.V+h.g.H+1)*L) at time
  change t≤F+1+u at cost
  have first:F+1≤O*(F+1):=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have total:O*(F+1)+O*(R+784*(h.g.V+h.g.H+1)*L)≤O*P:=by rw [←Nat.mul_add];apply Nat.mul_le_mul_left;omega
  refine ⟨t,by change t≤O*P;omega,space_mono done_ ?_⟩
  change max F (R+256*L)≤P;omega
#print axioms prime_physical
end Paper7.QuantumPrimeRoot
end
