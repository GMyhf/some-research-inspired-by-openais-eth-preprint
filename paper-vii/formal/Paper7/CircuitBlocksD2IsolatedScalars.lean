import Paper7.CircuitBlocksD2HeightProgram
import Paper7.CircuitBlocksD2ResidueProgram

/-! With no physical edges, the only spin assignment is empty at every
original port. Both integer-entry interfaces return the product of all
isolated scalars, with a polynomial time factor and additive local space. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

theorem isolated (g:Data) (f:Entry g) (empty:g.E=0):NativeNetwork.contraction (network g f)=∏i,f i []:=by
  rw [←integer_value,NativeIntegerMonomial.contraction]
  have item (σ:Fin g.E→Bool) (i:Fin (g.V+g.H)):value g f i σ=f i []:=by
    let z:Task:=⟨g,3,[]⟩
    rw [actual_value (z:=z)]
    have cap:=port_length (NativeDfsLeaf.OwnerFile.Query.mk (problem z f).geom σ i)
    have nil:(NativeDfsLeaf.OwnerFile.Query.mk (problem z f).geom σ i).ports=[]:=
      List.length_eq_zero_iff.mp (Nat.le_zero.mp (cap.trans (show z.g.E≤0 by change g.E≤0;omega)))
    rw [nil]
  simp only [item,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,empty,pow_zero,one_nsmul]

theorem isolated_heights (D:Decider) (o:Fin D.k):
    ∃Z:Decider,∃out:Fin Z.k,∃A e:ℕ,∀(j:Heights.Given) (f:Entry j.g) (T W:ℕ),
      j.g.E=0→(∀σ i,(f i (Heights.ports j σ i)).natAbs≤2^(j.bounds i))→Heights.RealEntries j f D o T W→
      let P:=A*((Heights.source j).length+1)^e
      ∃t≤2*P*(1+T),FileCall.Returns Z out (Fields.word (Heights.source j))
        (Fields.word (NativeCRTIntegerFile.file (Heights.budget j) (∏i,f i []))) t (P+4096*W):=by
  obtain ⟨Z,out,A,e,calc_⟩:=Heights.source_file D o
  refine ⟨Z,out,A,e,?_⟩;intro j f T W empty height actual
  have r:=calc_ j f T W height actual
  simpa only [empty,pow_zero,isolated j.g f empty] using r

theorem isolated_residue (D:Decider) (o:Fin D.k):
    ∃Z:Decider,∃out:Fin Z.k,∃A e:ℕ,∀(B₀ B:ℕ) (g:Data) (archive:Word) (f:Entry g) (T W:ℕ),
      g.E=0→B₀+2≤B→(∏i,f i []).natAbs≤2^B₀→
      (∀q<NativeD2ReplySource.count B,∀prime:q.Prime,q≠2→Residue.RealEntries ⟨g,q,archive⟩ f prime D o T W)→
      let x:=Batch.Measured.bare (container B g archive);let P:=A*(x.length+1)^e
      ∃t≤2*P*(1+T),FileCall.Returns Z out (Fields.word x)
        (Fields.word (NativeCRTIntegerFile.file B (∏i,f i []))) t (P+4096*W):=by
  obtain ⟨Z,out,A,e,calc_⟩:=Residue.original_file D o
  refine ⟨Z,out,A,e,?_⟩;intro B₀ B g archive f T W empty budget h actual
  have r:=calc_ B₀ B g archive f T W budget ((isolated g f empty).symm ▸ h) actual
  simpa only [empty,pow_zero,isolated g f empty] using r

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.isolated
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.isolated_heights
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.isolated_residue

