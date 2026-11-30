import Paper7.CircuitBlocksDeployedQuery
import Paper7.CircuitBlocksDeployedReversal
import Paper7.BackdoorPhysicalOrdinaryReturn
/-! One real hidden-assignment enumeration for a block request, including the
physical change of endianness and the signed-file header. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment
open Source SharedCircuit TruthCNF BlockEntry Emit NativeDfsControl NativeDfsControl.Files
open NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem gate_count (x:Partition):x.g≤x.S:=by
  let W:=CircuitEncoding.Code.width x.w x.g
  have length_:x.S=x.g*(6+2*W)+4*W+1:=CircuitEncoding.Code.size _
  have n:=Nat.le_mul_of_pos_right x.g (show 0<6+2*W by omega)
  omega

theorem query_size (q:Question):q.source.length≤320*(q.x.main+1)^2:=by
  let x:=q.x;let n:=x.main
  have size_:=Emit.original_size x.O x.P x.output Emit.dark Emit.dark x.labels
  have arch:x.original.length≤12*(n+1)^2:=size_.1.trans size_.2
  have total_:total x.O x.P=x.I:=pin_count x.O x.P
  have M:x.M≤4*x.I:=edge_count x.O x.P
  have node:x.L=x.b+x.I:=by change x.b+total x.O x.P=x.b+x.I;rw [total_]
  have en:n=x.S+x.w+x.I:=rfl
  have left:x.L≤n:=by have:=gate_count x;have:=x.labels;omega
  have right:x.R*2=x.M:=rfl
  have m:x.I≤n:=by change x.I≤x.S+x.w+x.I;omega
  have spin:q.spins.length≤x.M:=spins_size q
  have big:n+1≤(n+1)^2:=by rw [pow_two];exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [Question.source,Product.pair_size,Product.pair_size,CircuitEncoding.Code.field_length]
  change 2*x.original.length+(2*(7*(x.L+x.R)+24*x.M+1)+q.spins.length+1)+1≤320*(n+1)^2
  omega

theorem block_file:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀q:Block,
    let P:=A*(q.val.x.main+1)^e
    ∃t≤2^q.val.x.height*P,FileCall.Returns D o (Fields.word q.val.source) (Fields.word q.val.result) t P:=by
  obtain ⟨D,a,K,k,local_⟩:=standard_entry
  let src:=Question.source∘(Subtype.val:Block→Question)
  have after_:Prints (fun q:Block=>pair q.le (src q)) (Question.result∘Subtype.val):=by
    have head_:Prints (fun q:Block=>pair q.le (src q)) Block.le:=(copy _).first
    exact ((head_.then_ (reverse_file.reindex Block.le)).tag false)
  obtain ⟨Z,o,B,b,ported⟩:=callback block_request after_ (QuadraticVerifier.BackdoorCount.LeafPorts.binary engine2 D a) (QuadraticVerifier.BackdoorCount.LeafPorts.output engine2 D a)
  have fee:PolyBound (fun n=>B*(320*(n+1)^2+(n+1)+1)^b+K*(n+1)^k):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee;refine ⟨Z,o,A,e,?_⟩;intro q
  let x:=q.val.x;let j:=q.name;let Y:=fun i=>q.val.σ (blockEdge x.O x.P j i)
  let n:=x.main;let work:=K*(n+1)^k;let P:=A*(n+1)^e
  have entry:q.le=BitStream.low (x.w+1) (amount x.O x.P j x.output Y) []:=by
    change BitStream.low (x.w+1) (x.amount_ q.val.i q.val.spins) []=_
    rw [Partition.amount_,dif_pos q.property,selected_block q.val q.property,bits_ofFn];rfl
  obtain ⟨t,ht,run_⟩:=local_ x.O x.P j x.output Y x.labels
  have call_:=QuadraticVerifier.BackdoorCount.LeafPorts.converted engine2 D a (Fields.word q.actual) t work (BitStream.low (x.w+1) (amount x.O x.P j x.output Y) []) run_
  rw [←entry] at call_
  obtain ⟨u,hu,done_⟩:=ported q t work call_
  let bill:=B*(q.val.source.length+q.le.length+1)^b
  have len:q.le.length=x.w+1:=BitStream.low_length ..
  have wid:x.w≤n:=by change x.w≤x.S+x.w+x.I;omega
  have srcBound:q.val.source.length≤320*(n+1)^2:=query_size _
  have price:bill+work≤P:=by
    apply (Nat.add_le_add_right (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (show q.val.source.length+q.le.length+1≤320*(n+1)^2+(n+1)+1 by omega) b)) work).trans
    exact pay n
  have he:hidden x.O x.P j≤x.height:=Finset.le_sup (f:=hidden x.O x.P) (Finset.mem_univ j)
  have tcap:t≤2^x.height*work:=ht.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he))
  have hh:bill≤2^x.height*bill:=Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  refine ⟨u,?_,space_mono done_ price⟩
  change u≤bill+t at hu;apply hu.trans
  exact (Nat.add_le_add hh tcap).trans ((Nat.mul_add ..) ▸ Nat.mul_le_mul_left (2^x.height) price)

end Paper7.CircuitBlocks.Boundary.Deployment
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.block_file
