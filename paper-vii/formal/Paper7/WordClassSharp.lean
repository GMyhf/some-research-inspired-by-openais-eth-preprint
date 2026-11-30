import Paper7.WordClassAdvice
import Paper7.NativeValueCNFRootReduction

noncomputable section
namespace Paper7.WordClass.Advice
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Physical
attribute [local irreducible] Prints Computes

/-- Exact canonical binary output on every raw input, with polynomial-length
advice for one ordinary polynomial-time machine. -/
def counts_in_FPadvice:Prop:=
  ∀F:Input→ℕ,SharpP F→Advised Fields.bits (fun x=>Fields.natField (F x))

theorem sharp_equivalence : Advised CNFRoot.source CNFRoot.output ↔ counts_in_FPadvice := by
  constructor
  · intro solver F witness
    obtain ⟨V,c,d,same⟩:=witness
    by_cases pos:0<c
    · let job:=fun x=>(CNFRoot.padded (CNFRoot.job V c d pos x)).val
      have red:Prints Fields.bits (CNFRoot.source∘job):=CNFRoot.reduced V c d pos
      apply congr (pre red (reindex solver job))
      intro x
      exact (CNFRoot.value_eq V c d pos x).trans (congrArg Fields.natField (same x).symm)
    · have hc:c=0:=by omega
      subst c
      exact congr (plain (CNFRoot.zero_fp V d)) (fun x=>congrArg Fields.natField (same x).symm)
  · intro h
    obtain ⟨F,hF,same⟩:=CNFRoot.sharp
    let emb:=fun p=>Fields.word (CNFRoot.source p)
    have copy_:Prints CNFRoot.source (Fields.bits∘emb):=(copy _).congr (fun _=>(Fields.bits_word _).symm)
    exact congr (pre copy_ (reindex (h F hF) emb)) (fun p=>congrArg Fields.natField (same p))

end Paper7.WordClass.Advice
#print axioms Paper7.WordClass.Advice.sharp_equivalence
