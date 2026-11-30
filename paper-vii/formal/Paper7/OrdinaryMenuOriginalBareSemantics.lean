import Paper7.OrdinaryMenuOriginalLabeledQueries
import Paper7.OrdinaryMenuOriginalBareClass
import Paper7.OrdinaryMenuSmallPhysicalDigits

/-! Literal four-field semantics on every bare permission order and every eligible signed physical bit. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic
open NativeDfsControl NativeDfsControl.Files PermissionModulusSchedule
namespace FixedSigns.Original
open LiteralFiles LiteralFiles.Explicit OrdinaryMenuDiagonal
def AllSmall (T:Files.Word→Bool):Prop:=
  ∀(z:PermissionRaw.Job) (x:FiniteRoot.Linear.Sources 3 (Layout.minimum 3)),
    FiniteRoot.Linear.name x=PermissionRaw.formula z→
    ∀(t:(FiniteRoot.Linear.shape x).Node) (j:Fin ((FiniteRoot.Linear.shape x).many t))
      (c:Fin (degree (FiniteRoot.Linear.shape x).s)) (i:Fin ((FiniteRoot.Linear.shape x).width t))
      (elig:(FiniteRoot.Linear.shape x).cut ≤ i.val),
      T (address (PermissionRaw.source z) (tally t.val.val) (tally j.val) (tally c.val) (tally i.val))=
        (FiniteRoot.Linear.ask (FiniteRoot.Linear.every x t j c i elig)).answer
theorem all_digits:∃T:Files.Word→Bool,AllSmall T ∧ (∀q:Query,T (address_ q)=answer q) ∧ DigitClass T:=by
  obtain ⟨T,sm,lg,power⟩:=exact_class
  refine ⟨T,?_,lg,power⟩
  intro z x same t j c i h
  exact sm z (FiniteRoot.Linear.every x t j c i h) same
open LiteralFiles.Layout LiteralFiles.Layout.RootJob
private abbrev activeDegree : 3≤3:=by decide
def AllLarge (T:Files.Word→Bool):Prop:=
  ∀(a:Host)(t:((root a).grid activeDegree).z.points)(q:Fin (((root a).grid activeDegree).count t))
    (c:Fin (degree (root a).l.scale))(i:Fin (((root a).grid activeDegree).w t)),(root a).l.M/16 ≤ i.val →
    T (address (file a) (tally t.val.val) (tally q.val) (tally c.val) (tally i.val))=
      Linear.Original.numerical activeDegree (root a) t q c i
theorem original_language:∃T:Files.Word→Bool,AllSmall T ∧ AllLarge T ∧ DigitClass T:=by
  obtain ⟨T,small,large,power⟩:=all_digits
  exact ⟨T,small,all_points large,power⟩
end FixedSigns.Original
open NativeDfsControl NativeDfsControl.Files PermissionModulusSchedule CNFCloning
open LiteralFiles LiteralFiles.Explicit LiteralFiles.FiniteRoot.PhysicalDigits
namespace FixedSigns.Original
open OrdinaryMenuDiagonal

def PhysicalSmall (T:Files.Word→Bool):Prop:=∀(z:PermissionRaw.Job)(l:Layout),
  l.p=PermissionRaw.formula z→lam l.p<Layout.minimum 3→
  ∀(t:(signedShape l).Node)(j:Fin ((signedShape l).many t))(c:Fin (degree l.variables_))
    (i:Fin ((signedShape l).width t)),(l.M / 16) ≤ i.val→
    T (address (PermissionRaw.source z) (tally t.val.val) (tally j.val) (tally c.val) (tally i.val))=
      FiniteRoot.Payload.digit (FiniteRoot.Payload.signed l t.val) (FiniteRoot.PhysicalDigits.probe (signedShape l) t j (signed_room l t)) 0 c.val i.val

theorem actual_language:∃T:Files.Word→Bool,PhysicalSmall T ∧ AllLarge T ∧ DigitClass T:=by
  obtain ⟨T,small,large,power⟩:=original_language
  refine ⟨T,?_,large,power⟩
  intro z l same below t j c i hi
  have occ:∀v,Fintype.card (Fiber l.p.F v)≤3:=by
    rw [same]
    exact PermissionRaw.occurrences z
  let x:=FiniteRoot.PhysicalDigits.linear l below occ
  exact (small z x same t j (Fin.cast (signed_degree l).symm c) i hi).trans
    (signed_bit l below occ t j c i hi)
end FixedSigns.Original
#print axioms FixedSigns.Original.original_language
#print axioms FixedSigns.Original.actual_language
end Paper7.OrdinaryMenuPublic
