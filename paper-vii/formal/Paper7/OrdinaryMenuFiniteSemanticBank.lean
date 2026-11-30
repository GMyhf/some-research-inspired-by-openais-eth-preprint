import Paper7.OrdinaryMenuSemanticCases

/-! Hardwire a finite set of *semantic* physical addresses. Each lookup
compares the original formula and four supplied fields. There can be
infinitely many original words for one entry in the bank. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
open NativeDfsControl NativeDfsControl.Files
open scoped Classical

theorem finite_bank {A:Type} [Finite A] (key:A→Key) (value:A→Bool)
    (consistent:∀a b,key a=key b→value a=value b) {L:Files.Word→Bool}
    (o:CountingLanguage.OneCount L):
    ∃T:Files.Word→Bool,∃u:CountingLanguage.OneCount T,u.Z=o.Z ∧ u.q=o.q ∧
      (∀(q:Question) (a:A),q.key=key a→T q.raw=value a) ∧
      ∀q:Question,(∀a,q.key≠key a)→T q.raw=L q.raw:=by
  letI:Fintype A:=Fintype.ofFinite A
  let keys:List Key:=Finset.univ.toList.map key
  let bit:=fun k:Key=>decide (∃a,key a=k ∧ value a=true)
  have occurs (k:Key):k∈keys ↔ ∃a,key a=k:=by simp [keys]
  have at_ (a:A):bit (key a)=value a:=by
    apply Bool.eq_iff_iff.mpr
    change decide (∃b,key b=key a ∧ value b=true)=true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨b,e,v⟩
      exact (consistent b a e).symm.trans v
    · exact fun h=>⟨a,rfl,h⟩
  obtain ⟨T,u,Z,Q,read⟩:=corrected o bit keys
  refine ⟨T,u,Z,Q,?_,?_⟩
  · intro q a h
    rw [read,result,if_pos ((occurs q.key).mpr ⟨a,h.symm⟩),h,at_]
  · intro q none_
    have absent:q.key∉keys:=by
      intro found
      obtain ⟨a,pin⟩:=(occurs q.key).mp found
      exact none_ a pin.symm
    rw [read,result,if_neg absent]
    rfl

#print axioms finite_bank
end Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
