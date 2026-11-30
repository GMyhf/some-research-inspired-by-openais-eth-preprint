import Paper7.CircuitBlocksD2OriginalProgram
import Paper7.CircuitBlocksD2ResidueValidity

/-! The residue-only input has no per-entry magnitude bound. Every query of
the local program includes its current odd prime in the ordinary input. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Residue
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsNetwork.BareGraph

attribute [local irreducible] NativeIntegerMonomial.residue coefficient problem NativeDfsActive.Direct.Problem.valid NativeNetwork.contraction NativeIntegerMonomial.contraction FileCall.Returns
set_option maxHeartbeats 400000 in
theorem original_file (D:Decider) (o:Fin D.k):
    ∃Z:Decider,∃out:Fin Z.k,∃A e:ℕ,∀(B₀ B:ℕ) (g:Data) (archive:Word) (v:Entry g) (T W:ℕ),
      B₀+2≤B→(NativeNetwork.contraction (network g v)).natAbs≤2^B₀→
      (∀q<NativeD2ReplySource.count B,∀prime:q.Prime,q≠2→RealEntries ⟨g,q,archive⟩ v prime D o T W)→
      let x:=Batch.Measured.bare (container B g archive);let P:=A*(x.length+1)^e
      ∃t≤(2^g.E+1)*P*(1+T),FileCall.Returns Z out (Fields.word x)
        (Fields.word (NativeCRTIntegerFile.file B (NativeNetwork.contraction (network g v)))) t (P+4096*W):=by
  obtain ⟨L,l,J,j,local_⟩:=valid D o
  obtain ⟨F,f,K,k,single⟩:=direct_valid L l J j
  obtain ⟨Z,out,A,e,run_⟩:=all_primes F f K k 784 256
  refine ⟨Z,out,A,e,?_⟩;intro B₀ B g archive v T W budget bound calls
  have high:(NativeNetwork.contraction (network g v)).natAbs≤2^B:=
    bound.trans (Nat.pow_le_pow_right (by decide:0<2) (by omega))
  apply run_ B g archive v 0 T W (2^g.E+1) (Nat.zero_lt_succ _) high
  intro q hq prime odd
  let z:Task:=⟨g,q,archive⟩
  have localRun:=local_ z v prime T W (calls q hq prime odd)
  exact single z v prime 0 T W localRun

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Residue
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Residue.original_file

