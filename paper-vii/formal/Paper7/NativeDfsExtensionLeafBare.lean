import Paper7.NativeDfsExtensionLeafSource
/-! Polynomial local overhead is measured against the actual standard
leaf request. The original external evaluator's time and work space
remain separately charged. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Leaf.Bare
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
open scoped BigOperators

theorem run (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,
    ∀(a:Problem) (val:ℕ→ℕ→Cell a.s) (T W:ℕ),
    (∀h<2^a.E,∀j<a.N,∃u≤T,FileCall.Returns D d (Fields.word (pair (pair a.context_ (NativeDfsLeaf.MaskFile.mask a.E h)) (tally j)))
      (Fields.word (block a.s (val h j))) u W)→
    let P:=C*(a.source.length+1)^e
    let sum_:=∑h∈Finset.range (2^a.E),Product.total 1 (val h) a.N
    ∃u≤(2^a.E+1)*(P+784*(a.N+1)*T),FileCall.Returns Z o (Fields.word a.source)
      (Fields.word (block a.s sum_)) u (P+256*W):=by
  obtain ⟨L,l,A,i,masks⟩:=MaskSum.ordinary D d
  obtain ⟨Z,o,B,b,change_⟩:=forward initialized L l
  have fee:PolyBound (fun n=>A*(100*(n+1)^3+1)^i+B*(n+1)^b+2):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,all_⟩:=fee;refine ⟨Z,o,C,e,?_⟩;intro a val T W live
  let K:=MaskSum.scale a.context_ a.s a.N a.E;let P:=A*(K+1)^i;let Q:=B*(a.source.length+1)^b;let cap:=C*(a.source.length+1)^e
  let S:=∑h∈Finset.range (2^a.E),Product.total 1 (val h) a.N;let extra:=784*(a.N+1)*T
  have pay:P+Q+2≤cap:=by
    have pk:P≤A*(100*(a.source.length+1)^3+1)^i:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (scale_cost a) 1) _)
    have fee':A*(100*(a.source.length+1)^3+1)^i+Q+2≤cap:=all_ a.source.length;omega
  obtain ⟨t,ht,returned⟩:=masks a.context_ a.s a.N a.E val T W live
  obtain ⟨u,hu,ended⟩:=change_ a (Fields.word (block a.s S)) t (P+256*W) returned
  change t≤(2^a.E+1)*(P+extra) at ht
  change ∃u≤(2^a.E+1)*(cap+extra),FileCall.Returns Z o _ _ u (cap+256*W)
  refine ⟨u,?_,space_mono ended (by change max Q (P+256*W)≤cap+256*W;omega)⟩
  have gain:cap-P≤(2^a.E+1)*(cap-P):=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have cut:(2^a.E+1)*(cap+extra)=(2^a.E+1)*(P+extra)+(2^a.E+1)*(cap-P):=by rw [←Nat.mul_add];congr 1;omega
  rw [cut];change u≤Q+1+t at hu;omega

end Paper7.NativeDfsExtension.Leaf.Bare
#print axioms Paper7.NativeDfsExtension.Leaf.Bare.run
