import Paper7.CircuitBlocksD2RecursiveRate

/-! Two original integer interfaces share the same polynomial and word
conventions. Only the single proof of the D1 running time is factored
out. Correctness and every physical file conversion are already fixed. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeDfsActive NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def TimedRoots:Prop:=∀(L:Decider) (l:Fin L.k),∃D:Decider,∃d:Fin D.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧ RootRate L l D d A e c C
attribute [local irreducible] NativeIntegerMonomial.residue coefficient problem NativeDfsActive.Direct.Problem.valid NativeNetwork.contraction NativeIntegerMonomial.contraction FileCall.Returns Batch.Measured.bare Fields.word

theorem signed_clock (roots:TimedRoots) (D:Decider) (o:Fin D.k):∃Z:Decider,∃out:Fin Z.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
    ∀(B:ℕ) (g:Data) (archive:Word) (s:Sign g) (b:Magnitude g) (height T W:ℕ),
      (NativeNetwork.contraction (network g (entries s b))).natAbs≤2^B→
      (∀q<NativeD2ReplySource.count B,∀prime:q.Prime,q≠2→OriginalEntries ⟨g,q,archive⟩ s b prime D o height T W)→
      let x:=Batch.Measured.bare (container B g archive);let P:=A*(x.length+height+1)^e
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee g.E (degree g)) ∧
        FileCall.Returns Z out (Fields.word x)
          (Fields.word (NativeCRTIntegerFile.file B (NativeNetwork.contraction (network g (entries s b))))) t (P+c*W):=by
  obtain ⟨L,l,B,b,local_⟩:=validity D o
  obtain ⟨tree,port,k,j,c,C,C0,backend⟩:=roots L l
  obtain ⟨R,r,G,g,prime_⟩:=prime_rate L l tree port k j c C C0 backend B b
  obtain ⟨Z,out,A,e,global_⟩:=whole_rate R r G g c C C0
  refine ⟨Z,out,A,e,16*c,C,C0,?_⟩;intro budget graph_ archive s bits height T W bound entry_
  apply global_ budget graph_ archive (entries s bits) height T W bound
  intro q hq prime odd
  let z:Task:=⟨graph_,q,archive⟩
  exact prime_ z (entries s bits) prime height T W (local_ z s bits prime height T W (entry_ q hq prime odd))

theorem residue_clock (roots:TimedRoots) (D:Decider) (o:Fin D.k):∃Z:Decider,∃out:Fin Z.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
    ∀(B₀ B:ℕ) (g:Data) (archive:Word) (v:Entry g) (T W:ℕ),
      B₀+2≤B→(NativeNetwork.contraction (network g v)).natAbs≤2^B₀→
      (∀q<NativeD2ReplySource.count B,∀prime:q.Prime,q≠2→Residue.RealEntries ⟨g,q,archive⟩ v prime D o T W)→
      let x:=Batch.Measured.bare (container B g archive);let P:=A*(g.E+B+description g archive+1)^e
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee g.E (degree g)) ∧
        FileCall.Returns Z out (Fields.word x)
          (Fields.word (NativeCRTIntegerFile.file B (NativeNetwork.contraction (network g v)))) t (P+c*W):=by
  obtain ⟨L,l,B,b,local_⟩:=Residue.valid D o
  obtain ⟨tree,port,k,j,c,C,C0,backend⟩:=roots L l
  obtain ⟨R,r,G,g,prime_⟩:=prime_rate L l tree port k j c C C0 backend B b
  obtain ⟨Z,out,A,e,global_⟩:=whole_rate R r G g c C C0
  refine ⟨Z,out,A*33^e,e,16*c,C,C0,?_⟩
  intro b₀ budget graph_ archive v T W room bound entry_
  have abs_:(NativeNetwork.contraction (network graph_ v)).natAbs≤2^budget:=
    bound.trans (Nat.pow_le_pow_right (by decide:0<2) (by omega))
  have one (q:ℕ) (hq:q<NativeD2ReplySource.count budget) (prime:q.Prime) (odd:q≠2):=
    prime_ (⟨graph_,q,archive⟩:Task) v prime 0 T W (by
      simpa only [Nat.add_zero] using local_ (⟨graph_,q,archive⟩:Task) v prime T W (entry_ q hq prime odd))
  obtain ⟨t,ht,ret⟩:=global_ budget graph_ archive v 0 T W abs_ one
  let n:=graph_.E+budget+description graph_ archive
  let x:=Batch.Measured.bare (container budget graph_ archive);let P:=A*33^e*(n+1)^e
  have cap:x.length+1≤33*(n+1):=by have raw:=residue_source_size budget graph_ archive;change x.length≤32*(n+1) at raw;omega
  have budget_:A*(x.length+0+1)^e≤P:=by
    rw [Nat.add_zero];apply (Nat.mul_le_mul_left A (Nat.pow_le_pow_left cap e)).trans_eq
    dsimp only [P];rw [Nat.mul_pow,Nat.mul_assoc]
  have F0:0≤(2:ℝ)^(C*CircuitBlocks.fee graph_.E (degree graph_)):=Real.rpow_nonneg (by norm_num) _
  exact ⟨t,ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr budget_)
    (add_nonneg zero_le_one (Nat.cast_nonneg _))) F0),space_mono ret (Nat.add_le_add_right budget_ _)⟩

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.signed_clock
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.residue_clock

