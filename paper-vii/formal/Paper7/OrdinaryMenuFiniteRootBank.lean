import Paper7.OrdinaryMenuFiniteRootAddresses
import Paper7.OrdinaryMenuFiniteSemanticBank

/-! On a finite family of signed formulas, each root has its own finite
numerical sheet. All repetitions of the same original input geometry
have the same semantic address independently of their raw spelling. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot
open NativeDfsControl NativeDfsControl.Files
open scoped Classical
abbrev Queries {A:Type} (h:A→Shape):=(a:A)×(h a).High

def key {A:Type} (name:A→Formula) (h:A→Shape) (q:Queries h):ParsedCNF.Key:=
  (name q.1,(h q.1).fields q.2)

theorem key_injective {A:Type} (name:A→Formula) (inj:Function.Injective name) (h:A→Shape):
    Function.Injective (key name h):=by
  rintro ⟨a,x⟩ ⟨b,y⟩ eq_
  have owner:a=b:=inj (congrArg Prod.fst eq_)
  cases owner
  have slot:x=y:=(h a).fields_injective (congrArg Prod.snd eq_)
  cases slot
  rfl

theorem bank {A:Type} [Finite A] (name:A→Formula) (inj:Function.Injective name)
    (h:A→Shape) (bit:Queries h→Bool) {L:Files.Word→Bool} (one:CountingLanguage.OneCount L):
    ∃T:Files.Word→Bool,∃u:CountingLanguage.OneCount T,u.Z=one.Z ∧ u.q=one.q ∧
      (∀(q:ParsedCNF.Question) (z:Queries h),q.key=key name h z→T q.raw=bit z) ∧
      ∀q:ParsedCNF.Question,(∀a,q.view.p≠name a)→T q.raw=L q.raw:=by
  obtain ⟨T,u,Z,Q,good,other⟩:=ParsedCNF.finite_bank (key name h) bit
    (fun a b eq_=>congrArg bit (key_injective name inj h eq_)) one
  exact ⟨T,u,Z,Q,good,fun q absent=>other q (fun z same=>absent z.1 (congrArg Prod.fst same))⟩

#print axioms key_injective
#print axioms bank
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot
