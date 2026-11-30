import Paper7.CircuitBlocksD2TimedRoots

/-! Two original D2 programs, with the complete recursive ordinary machine,
all prime generation and final signed binary extraction instantiated. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem original_residues (D:Decider) (o:Fin D.k):∃Z:Decider,∃out:Fin Z.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
    ∀(B₀ B:ℕ) (g:Data) (archive:Word) (v:Entry g) (T W:ℕ),
      B₀+2≤B→(NativeNetwork.contraction (network g v)).natAbs≤2^B₀→
      (∀q<NativeD2ReplySource.count B,∀prime:q.Prime,q≠2→Residue.RealEntries ⟨g,q,archive⟩ v prime D o T W)→
      let x:=Batch.Measured.bare (container B g archive);let P:=A*(g.E+B+description g archive+1)^e
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee g.E (degree g)) ∧
        FileCall.Returns Z out (Fields.word x)
          (Fields.word (NativeCRTIntegerFile.file B (NativeNetwork.contraction (network g v)))) t (P+c*W) :=
  residue_clock timed_roots D o

namespace Heights

theorem original_budget (D:Decider) (o:Fin D.k):∃Z:Decider,∃out:Fin Z.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
    ∀(j:Given) (f:Entry j.g) (T W:ℕ),
      (∀σ i,(f i (ports j σ i)).natAbs≤2^(j.bounds i))→RealEntries j f D o T W→
      let P:=A*(j.g.E+budget j+description j.g j.archive+1)^e
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee j.g.E (degree j.g)) ∧
        FileCall.Returns Z out (Fields.word (source j))
          (Fields.word (NativeCRTIntegerFile.file (budget j) (NativeNetwork.contraction (network j.g f)))) t (P+c*W) :=
  source_rate timed_roots D o
end Heights

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.original_residues
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights.original_budget
