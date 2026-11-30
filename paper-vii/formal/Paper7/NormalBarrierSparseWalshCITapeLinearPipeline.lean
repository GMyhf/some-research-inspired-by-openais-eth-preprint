import Paper7.NormalBarrierSparseWalshCITapeSignedBuckets

/-! Sequential composition through standard ordinary tape files while
retaining linear dependence on the large volume. The intermediate
file size is bounded from the actual preceding computation. -/
namespace Paper7.NormalBarrier.SparseWalshCI.LinearPipeline
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def Fast {α:Type} (src out:α→Word) (N:α→ℕ):Prop:=∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀p:α,
  ∃t≤N p*(A*((src p).length+1)^e),FileCall.Returns D o (Fields.word (src p)) (Fields.word (out p)) t t
def Stage {α:Type} (src x y:α→Word):Prop:=∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀p:α,
  ∃t≤((x p).length+1)*(A*((src p).length+1)^e),FileCall.Returns D o (Fields.word (x p)) (Fields.word (y p)) t t

theorem compose {α:Type} {src x y:α→Word} {N:α→ℕ} (pos:∀p,0<N p) (u:Fast src x N) (v:Stage src x y):Fast src y N := by
  obtain ⟨D,o,A,a,f⟩:=u
  obtain ⟨V,i,B,b,g⟩:=v
  let small:=fun n:ℕ=>A*(n+1)^a
  let fee:=fun n:ℕ=>small n+1+(n+1+small n)*(B*(n+1)^b)
  have poly:PolyBound fee:=by dsimp only [small,fee];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,rate⟩:=poly
  refine ⟨call D o V,slot o i,K,k,?_⟩;intro p
  let n:=(src p).length;let m:=N p;let l:=(x p).length
  obtain ⟨t,pt,st⟩:=f p;obtain ⟨s,ps,ss⟩:=g p
  obtain ⟨z,pz,sz⟩:=FileCall.executed D o V i _ _ _ _ _ _ _ st ss
  have output:=Preparation.Decoder.size (show Preparation.Decoder.At D o (Fields.word (src p)) (Fields.word (x p)) t from ⟨t,le_rfl,st.1,st.2.1,st.2.2.1⟩)
  change l≤n+t at output
  change t≤m*small n at pt
  have idx:n+1≤m*(n+1):=Nat.le_mul_of_pos_left _ (pos p)
  have mid:l+1≤m*(n+1+small n):=by rw [Nat.mul_add m (n+1)];omega
  have term:s≤m*((n+1+small n)*(B*(n+1)^b)):=by
    apply ps.trans;rw [←Nat.mul_assoc m _ _];exact Nat.mul_le_mul_right _ mid
  refine ⟨z,le_trans ?_ (Nat.mul_le_mul_left m (rate n)),TapeSort.clock sz⟩
  change z≤m*(small n+1+(n+1+small n)*(B*(n+1)^b))
  rw [Nat.mul_add m _ ((n+1+small n)*(B*(n+1)^b)),Nat.mul_add m (small n) 1,Nat.mul_one]
  have positive:0<m:=pos p;omega

theorem shortNat {α:Type} {src:α→Word} {f:α→ℕ} (real:Computes src (fun p=>tally (f p))):
    ∃K k:ℕ,∀p,f p≤K*((src p).length+1)^k := by
  obtain ⟨K,k,r⟩:=real.size_bound
  exact ⟨K,k,fun p=>by simpa only [tally,List.length_replicate] using r p⟩

end Paper7.NormalBarrier.SparseWalshCI.LinearPipeline
#print axioms Paper7.NormalBarrier.SparseWalshCI.LinearPipeline.compose

