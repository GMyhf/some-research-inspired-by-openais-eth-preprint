import Paper7.CircuitLanguageResidueEvidence
import Paper7.CircuitLanguageShortWitness
import Paper7.CircuitLanguageSparseConjunction

/-! The ordinary sparse-language theorem at the original input length.
The short solver is obtained from weak NP applied to one concrete
polynomial-time verifier on every raw query. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueAcceleration
open ReductionLanguages

theorem checked (V : Verifier) (c e k : ℕ) (x : Input) (witness : Fin w→Bool) :
    FamilyDecision.answer (ResidueSearch.program V c e k) (pair x witness)=true ↔
      ResidueWitness.evidence V c e k (Fields.bits x) (List.ofFn witness):=by
  let q:=Fields.bits x
  let aux:=List.ofFn witness
  have raw : Fields.bits (pair x witness)=ResidueSegments.bytes q aux:=ShortWitness.original_pair x witness
  have len : (pair x witness).1=(ResidueSegments.bytes q aux).length:=by
    rw [←raw];exact List.length_ofFn.symm
  rw [ResidueSearch.answer,raw,len]
  exact ResidueEvidence.exact_ V c e k q aux

theorem shortNP (L : Language) (member : NP L) (k : ℕ) : NP (Sparse.queryLanguage L k):=by
  obtain ⟨V,c,e,correct⟩:=member
  obtain ⟨short,works⟩:=FamilyDecision.verifier (ResidueSearch.program V c e k)
  refine ⟨short,ResidueWitness.budgetC c e,ResidueWitness.budgetE k e,?_⟩
  intro x
  have semantic:=ResidueWitness.exact_ V c e k L correct (Fields.bits x)
  rw [Fields.word_bits] at semantic
  have length_ : (Fields.bits x).length=x.1:=List.length_ofFn
  rw [length_] at semantic
  apply semantic.trans
  exact exists_congr (fun y=>((works (pair x y)).trans (checked V c e k x y)).symm)

theorem strong (W : WeakNP) (L : Language) (member : NP L) (small : SparseDensity.Small L) : Strong L:=
  Exceptions.implications W L member small (fun k=>shortNP L member (k+1))

end Paper7.CircuitLanguages.Preparation.ResidueAcceleration
#print axioms Paper7.CircuitLanguages.Preparation.ResidueAcceleration.shortNP
#print axioms Paper7.CircuitLanguages.Preparation.ResidueAcceleration.strong
