import Paper7.CircuitBlocksD2OriginalProgram
import Paper7.CircuitBlocksD2ResidueValidity
import Paper7.NativeDfsHistoryOriginal

/-! The external solver invoked at every good prime is the actual full D1
history machine. Finite maxima of already demonstrated runs serve only as
proof witnesses, while every transition of the ordinary D2 driver still
depends exclusively on its original input data. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

theorem recursive_integer (L:Decider) (l:Fin L.k):∃Z:Decider,∃out:Fin Z.k,
    ∀(B:ℕ) (g:Data) (archive:Word) (f:Entry g),
      (NativeNetwork.contraction (network g f)).natAbs≤2^B→
      (∀q<NativeD2ReplySource.count B,∀_prime:q.Prime,q≠2→∃T W,(problem ⟨g,q,archive⟩ f).valid L l T W)→
      ∃t w,FileCall.Returns Z out (Fields.word (Batch.Measured.bare (container B g archive)))
        (Fields.word (NativeCRTIntegerFile.file B (NativeNetwork.contraction (network g f)))) t w:=by
  classical
  obtain ⟨D,d,tree⟩:=History.original L l 1
  obtain ⟨F,o,A,e,one⟩:=prime_root D d
  obtain ⟨Z,out,J,k,crt⟩:=Batch.Measured.complete F o
  refine ⟨Z,out,?_⟩;intro B g archive f ub leaves
  let u:=container B g archive;let fs:=weighted B g archive f ub;let N:=Batch.Measured.N u
  let P:=fun (i:Fin N) t w=>i.val.Prime→i.val≠2→FileCall.Returns F o
      (Fields.word (Batch.Measured.candidate ⟨u,i.val⟩)) (Fields.word (Batch.littleReply (value g f) i.val)) t w
  have calls (i:Fin N):∃t w,P i t w:=by
    by_cases live:i.val.Prime ∧ i.val≠2
    · let z:Task:=⟨g,i.val,archive⟩
      obtain ⟨T,W,vertices⟩:=leaves i.val i.isLt live.1 live.2
      obtain ⟨t,w,recur⟩:=tree (problem z f) T W (root_bounds z) vertices
      obtain ⟨v,_,answer⟩:=one z f live.1 t w recur
      exact ⟨v,_,fun _ _=>answer⟩
    · exact ⟨0,0,fun p h=>False.elim (live ⟨p,h⟩)⟩
  choose time space exec using calls
  obtain ⟨t,_,ret⟩:=crt fs (∑i,time i) (∑i,space i) (by
    intro q hq prime odd;let i:Fin N:=⟨q,hq⟩
    exact ⟨time i,Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i),
      space_mono (exec i prime odd) (Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i))⟩)
  have numeral:Batch.Measured.numeral fs=NativeCRTIntegerFile.file B (NativeNetwork.contraction (network g f)):=
    congrArg (NativeCRTIntegerFile.file B) (integer_value g f)
  rw [numeral] at ret;exact ⟨t,_,ret⟩

attribute [local irreducible] NativeIntegerMonomial.residue coefficient problem NativeDfsActive.Direct.Problem.valid NativeNetwork.contraction NativeIntegerMonomial.contraction FileCall.Returns

theorem recursive_signed (D:Decider) (o:Fin D.k):∃Z:Decider,∃out:Fin Z.k,
    ∀(B:ℕ) (g:Data) (archive:Word) (s:Sign g) (b:Magnitude g) (height T W:ℕ),
      (NativeNetwork.contraction (network g (entries s b))).natAbs≤2^B→
      (∀q<NativeD2ReplySource.count B,∀prime:q.Prime,q≠2→OriginalEntries ⟨g,q,archive⟩ s b prime D o height T W)→
      ∃t w,FileCall.Returns Z out (Fields.word (Batch.Measured.bare (container B g archive)))
        (Fields.word (NativeCRTIntegerFile.file B (NativeNetwork.contraction (network g (entries s b))))) t w:=by
  obtain ⟨L,l,K,k,local_⟩:=validity D o
  obtain ⟨Z,out,whole⟩:=recursive_integer L l
  refine ⟨Z,out,?_⟩;intro B g archive s b height T W bound real_
  apply whole B g archive (entries s b) bound;intro q hq prime odd
  let z:Task:=⟨g,q,archive⟩
  exact ⟨_,_,local_ z s b prime height T W (real_ q hq prime odd)⟩

theorem recursive_residue (D:Decider) (o:Fin D.k):∃Z:Decider,∃out:Fin Z.k,
    ∀(B₀ B:ℕ) (g:Data) (archive:Word) (f:Entry g) (T W:ℕ),
      B₀+2≤B→(NativeNetwork.contraction (network g f)).natAbs≤2^B₀→
      (∀q<NativeD2ReplySource.count B,∀prime:q.Prime,q≠2→Residue.RealEntries ⟨g,q,archive⟩ f prime D o T W)→
      ∃t w,FileCall.Returns Z out (Fields.word (Batch.Measured.bare (container B g archive)))
        (Fields.word (NativeCRTIntegerFile.file B (NativeNetwork.contraction (network g f)))) t w:=by
  obtain ⟨L,l,K,k,local_⟩:=Residue.valid D o
  obtain ⟨Z,out,whole⟩:=recursive_integer L l
  refine ⟨Z,out,?_⟩;intro B₀ B g archive f T W room bound real_
  have ub:(NativeNetwork.contraction (network g f)).natAbs≤2^B:=
    bound.trans (Nat.pow_le_pow_right (by decide:0<2) (by omega))
  apply whole B g archive f ub;intro q hq prime odd
  let z:Task:=⟨g,q,archive⟩
  exact ⟨_,_,local_ z f prime T W (real_ q hq prime odd)⟩

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.recursive_integer
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.recursive_signed
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.recursive_residue

