import Paper7.CircuitBlocksD2HeightProgram
import Paper7.CircuitBlocksD2RecursiveInteger

/-! From the individual real height fields and the bare original graph, the
ordinary driver forms B, runs the exact recursive D1 tree at each good prime,
and emits the signed integer. Each local value is read in its original port
order by the supplied entry device. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Batch.Measured.bare NativeIntegerMonomial.residue coefficient problem NativeDfsActive.Direct.Problem.valid NativeNetwork.contraction NativeIntegerMonomial.contraction FileCall.Returns Fields.word NativeCRTIntegerFile.file network

set_option maxHeartbeats 400000 in
theorem original (D:Decider) (o:Fin D.k):∃Z:Decider,∃out:Fin Z.k,∀(j:Given) (f:Entry j.g) (T W:ℕ),
    (∀σ i,(f i (ports j σ i)).natAbs≤2^(j.bounds i))→RealEntries j f D o T W→
    ∃t w,FileCall.Returns Z out (Fields.word (source j))
      (Fields.word (NativeCRTIntegerFile.file (budget j) (NativeNetwork.contraction (network j.g f)))) t w:=by
  obtain ⟨F,d,tree⟩:=recursive_signed D o
  obtain ⟨Z,out,J,k,send⟩:=forward prepared F d
  refine ⟨Z,out,?_⟩;intro j f T W height local_
  have b: (NativeNetwork.contraction (network j.g f)).natAbs≤2^(budget j):=by
    rw [←integer_value j.g f]
    apply NativeIntegerMonomial.printed_bound (value j.g f) j.bounds;intro i σ
    rw [actual_value (z:=⟨j.g,0,[]⟩)];unfold problem;exact height σ i
  have b':(NativeNetwork.contraction (network j.g (entries (signed f) (digits f)))).natAbs≤2^(budget j):=by rwa [decoded]
  obtain ⟨t,w,ret⟩:=tree (budget j) j.g j.archive (signed f) (digits f) (budget j) T W b'
    (fun q _ prime _=>local_bound j f height q prime D o T W local_)
  rw [decoded f,item_same] at ret
  let y:=Fields.word (NativeCRTIntegerFile.file (budget j) (NativeNetwork.contraction (network j.g f)))
  have normalized:FileCall.Returns F d (Fields.word ((Batch.Measured.bare ∘ item) j)) y t w:=ret
  obtain ⟨v,_,final_⟩:=send j y t w normalized
  exact ⟨v,_,final_⟩

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights.original

