import Paper7.NativeDfsBatchLoop
import Paper7.NativeDfsFileForward

/-! The collection loop is initialized by reading its true caller
context and unary count. The empty initial answer is written locally. -/
noncomputable section
namespace Paper7.NativeDfsBatch
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages

structure Problem where
  context_:Word
  N:ℕ
def Problem.source (a:Problem):Word:=pair a.context_ (tally a.N)

theorem initialized:Prints Problem.source (fun a=>state a.context_ 0 a.N []):=by
  have all_:=copy Problem.source
  exact all_.first.both ((constant _ []).both (all_.second.both (constant _ [])))

theorem ordinary (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,
      ∀(a:Problem) (at_:ℕ→Word) (T W:ℕ),0<a.N→
      (∀j<a.N,∃u≤T,FileCall.Returns D d (Fields.word (pair a.context_ (tally j))) (Fields.word (at_ j)) u W)→
      let P:=C*(a.source.length+(collected at_ a.N).length+1)^e
      ∃u≤(a.N+1)*(P+28*T),FileCall.Returns Z o (Fields.word a.source)
        (Fields.word (collected at_ a.N)) u (P+16*W):=by
  obtain ⟨L,l,A,i,loop⟩:=positive D d
  obtain ⟨Z,o,B,b,start⟩:=forward initialized L l
  have fee:PolyBound (fun n=>A*(n+2)^i+B*(n+1)^b+2):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=fee
  refine ⟨Z,o,C,e,?_⟩
  intro a at_ T W pos calls
  let n:=a.source.length+(collected at_ a.N).length
  let K:=scale a.context_ a.N at_
  let P:=A*(K+1)^i;let Q:=B*(a.source.length+1)^b;let cap:=C*(n+1)^e
  have sz:K≤n+1:=by
    simp only [K,scale,n,Problem.source,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
    omega
  have pcap:P≤A*(n+2)^i:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have qcap:Q≤B*(n+1)^b:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold n;omega) _)
  have cap_:P+Q+2≤cap:=by
    have fee_:A*(n+2)^i+B*(n+1)^b+2≤cap:=pay n
    omega
  obtain ⟨t,ht,done_⟩:=loop a.context_ a.N at_ T W pos calls
  obtain ⟨u,hu,returned⟩:=start a (Fields.word (collected at_ a.N)) t (P+16*W) done_
  change t≤(a.N+1)*(P+28*T) at ht
  change ∃u≤(a.N+1)*(cap+28*T),FileCall.Returns Z o _ _ u (cap+16*W)
  refine ⟨u,?_,space_mono returned (by change max Q (P+16*W)≤cap+16*W;omega)⟩
  have gain:cap-P≤(a.N+1)*(cap-P):=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have cut:(a.N+1)*(cap+28*T)=(a.N+1)*(P+28*T)+(a.N+1)*(cap-P):=by
    rw [←Nat.mul_add];congr 1;omega
  rw [cut]
  change u≤Q+1+t at hu
  omega

end Paper7.NativeDfsBatch
#print axioms Paper7.NativeDfsBatch.ordinary
