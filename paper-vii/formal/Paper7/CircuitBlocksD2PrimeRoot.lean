import Paper7.CircuitBlocksD2RootValidity
import Paper7.NativeDfsFileForward

noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeDfsActive NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem prime_root (D:Decider) (o:Fin D.k):∃Z:Decider,∃out:Fin Z.k,∃A e:ℕ,
    ∀(z:Task) (f:Entry z.g) (_prime:z.q.Prime) (t W:ℕ),
      FileCall.Returns D o (Fields.word (problem z f).source) (Fields.word (problem z f).answer) t W→
      let P:=A*((source z).length+1)^e
      ∃u≤P+1+t,FileCall.Returns Z out (Fields.word (source z)) (Fields.word (Batch.littleReply (value z.g f) z.q)) u (max P W):=by
  obtain ⟨Z,a,A,e,call_⟩:=forward original D o
  refine ⟨Z,a,A,e,?_⟩
  intro z f prime t W run_;rw [whole_reply z f prime] at run_
  exact call_ z _ t W run_

theorem direct_valid (L:Decider) (l:Fin L.k) (B k:ℕ):∃Z:Decider,∃out:Fin Z.k,∃A e:ℕ,
    ∀(z:Task) (f:Entry z.g) (_prime:z.q.Prime) (height T W:ℕ),
      let unitCost:=B*((source z).length+height+1)^k
      (problem z f).valid L l (unitCost+T) (unitCost+W)→let P:=A*((source z).length+height+1)^e
      ∃t≤(2^z.g.E+1)*(P+784*(z.g.V+z.g.H+1)*T),FileCall.Returns Z out (Fields.word (source z))
        (Fields.word (Batch.littleReply (value z.g f) z.q)) t (P+256*W):=by
  obtain ⟨R,r,J,h,root⟩:=Direct.ordinary L l
  obtain ⟨Z,out,A,a,one⟩:=prime_root R r
  obtain ⟨G,d,sz⟩:=original.computes.size_bound
  have fee:PolyBound (fun n=>A*(n+1)^a+1+J*(G*(n+1)^d+1)^h+784*(n+1)*(B*(n+1)^k)+256*(B*(n+1)^k)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,pay⟩:=fee;refine ⟨Z,out,C,c,?_⟩
  intro z f prime height T W;dsimp only;intro valid
  let x:=problem z f;let n:=(source z).length+height;let P:=C*(n+1)^c
  let L0:=B*(n+1)^k;let R0:=J*(x.source.length+1)^h;let Q:=A*((source z).length+1)^a
  let V0:=z.g.V+z.g.H+1;let O:=2^z.g.E+1
  have inc:(source z).length≤n:=Nat.le_add_right ..
  have gsize:x.source.length≤G*(n+1)^d:=(sz z).trans (Nat.mul_le_mul_left G (Nat.pow_le_pow_left (Nat.add_le_add_right inc 1) d))
  have rcap:R0≤J*(G*(n+1)^d+1)^h:=Nat.mul_le_mul_left J (Nat.pow_le_pow_left (Nat.add_le_add_right gsize 1) h)
  have qcap:Q≤A*(n+1)^a:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right inc 1) a)
  have sl:(source z).length=(z.g.E+z.g.V+z.g.H+z.q+(z.g.E+1)+(1+(z.g.V+z.g.H)*(z.q-2))+(content z).length+1)*8:=by
    unfold source Fields.bits;rw [List.length_ofFn,Batch.source_length]
  have vars:V0≤n+1:=by dsimp only [V0];omega
  have lm:784*V0*L0≤784*(n+1)*L0:=Nat.mul_le_mul_right L0 (Nat.mul_le_mul_left 784 vars)
  have bound:Q+1+R0+784*V0*L0+256*L0≤P:=by
    have bill:=pay n;change _≤P at bill;dsimp only [L0] at *;omega
  obtain ⟨u,hu,ret⟩:=root x (L0+T) (L0+W) valid
  obtain ⟨t,ht,done_⟩:=one z f prime u (R0+256*(L0+W)) ret
  have big:Q+1≤O*(Q+1):=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have increase:O*(Q+1+R0+784*V0*L0+784*V0*T)≤O*(P+784*V0*T):=Nat.mul_le_mul_left O (by omega)
  change u≤O*(R0+784*V0*(L0+T)) at hu
  change t≤Q+1+u at ht;rw [Nat.mul_add (784*V0),←Nat.add_assoc] at hu
  have split_:O*(Q+1+R0+784*V0*L0+784*V0*T)=O*(Q+1)+O*(R0+784*V0*L0+784*V0*T):=by ring
  rw [split_] at increase
  refine ⟨t,by change t≤O*(P+784*V0*T);omega,space_mono done_ ?_⟩
  change max Q (R0+256*(L0+W))≤P+256*W;rw [Nat.mul_add];omega


theorem direct (D:Decider) (o:Fin D.k):∃Z:Decider,∃out:Fin Z.k,∃A e:ℕ,
    ∀(z:Task) (s:Sign z.g) (b:Magnitude z.g) (prime:z.q.Prime) (height T W:ℕ),
      OriginalEntries z s b prime D o height T W→let P:=A*((source z).length+height+1)^e
      ∃t≤(2^z.g.E+1)*(P+784*(z.g.V+z.g.H+1)*T),FileCall.Returns Z out (Fields.word (source z))
        (Fields.word (Batch.littleReply (value z.g (entries s b)) z.q)) t (P+256*W):=by
  obtain ⟨L,l,B,k,vertex⟩:=validity D o
  obtain ⟨Z,out,A,e,run_⟩:=direct_valid L l B k
  exact ⟨Z,out,A,e,fun z s b prime height T W valid=>run_ z (entries s b) prime height T W (vertex z s b prime height T W valid)⟩

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.prime_root
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.direct
