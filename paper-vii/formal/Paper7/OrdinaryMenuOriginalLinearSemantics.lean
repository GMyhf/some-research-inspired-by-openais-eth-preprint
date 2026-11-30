import Paper7.OrdinaryMenuOriginalLinearQueries
import Paper7.OrdinaryMenuOriginalLinearClass
import Paper7.OrdinaryMenuSmallPhysicalDigits

/-! Every legal small physical point and each literal large-root address of the linear layout have the same byte-language and counting machine. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic
open NativeDfsControl NativeDfsControl.Files PermissionModulusSchedule
namespace LiteralFiles.Explicit
namespace Linear.Original
def AllSmall (δ:ℕ) (T:Files.Word→Bool):Prop:=
  ∀(x:FiniteRoot.Linear.Sources δ (Layout.minimum δ)) (w tail:Files.Word),
    let p:=FiniteRoot.Linear.name x
    PermissionIndexedFile.parse w=some (⟨p.n,p.F⟩,tail)→
    ∀(t:(FiniteRoot.Linear.shape x).Node) (j:Fin ((FiniteRoot.Linear.shape x).many t))
      (c:Fin (degree (FiniteRoot.Linear.shape x).s)) (i:Fin ((FiniteRoot.Linear.shape x).width t))
      (elig:(FiniteRoot.Linear.shape x).cut ≤ i.val),
      T (address w (tally t.val.val) (tally j.val) (tally c.val) (tally i.val))=
        (FiniteRoot.Linear.ask (FiniteRoot.Linear.every x t j c i elig)).answer

theorem all_digits {δ:ℕ} (three:3≤δ) (C e:ℕ) (co:0<C) (exp:0<e):
    ∃T:Files.Word→Bool,AllSmall δ T ∧ LargeCorrect (δ:=δ) three C e T ∧ DigitClass T:=by
  obtain ⟨T,sm,lg,power⟩:=exact_class three C e co exp
  refine ⟨T,?_,lg,power⟩
  intro x w tail _ input t j c i h
  exact sm (FiniteRoot.Linear.every x t j c i h) w tail input
open Layout Layout.RootJob
def AllLarge {δ:ℕ} (three:3≤δ) (C e:ℕ) (T:Files.Word→Bool):Prop:=
  ∀(j:RootJob δ)(w tail:Files.Word),PermissionIndexedFile.parse w=some (⟨j.l.p.n,j.l.p.F⟩,tail)→
    j.l.p.n≤C*(w.length+1)^e→∀(t:(j.grid three).z.points)(q:Fin ((j.grid three).count t))
      (c:Fin (degree j.l.scale))(i:Fin ((j.grid three).w t)),j.l.M/16 ≤ i.val →
    T (address w (tally t.val.val) (tally q.val) (tally c.val) (tally i.val))=numerical three j t q c i
theorem original_language {δ:ℕ} (three:3≤δ) (C e:ℕ) (co:0<C) (exp:0<e):
    ∃T:Files.Word→Bool,AllSmall δ T ∧ AllLarge (δ:=δ) three C e T ∧ DigitClass T:=by
  obtain ⟨T,small,large,power⟩:=all_digits three C e co exp
  exact ⟨T,small,all_points three large,power⟩
end Linear.Original
end LiteralFiles.Explicit
open NativeDfsControl NativeDfsControl.Files PermissionModulusSchedule CNFCloning
open LiteralFiles LiteralFiles.Explicit LiteralFiles.FiniteRoot.PhysicalDigits
namespace LiteralFiles.Explicit.Linear.Original

def PhysicalSmall (δ:ℕ) (T:Files.Word→Bool):Prop:=∀(l:Layout),
  (∀v,Fintype.card (Fiber l.p.F v)≤δ)→lam l.p<Layout.minimum δ→
  ∀(w tail:Files.Word),PermissionIndexedFile.parse w=some (⟨l.p.n,l.p.F⟩,tail)→
  ∀(t:(signedShape l).Node)(j:Fin ((signedShape l).many t))(c:Fin (degree l.variables_))
    (i:Fin ((signedShape l).width t)),(l.M / 16) ≤ i.val→
    T (address w (tally t.val.val) (tally j.val) (tally c.val) (tally i.val))=
      FiniteRoot.Payload.digit (FiniteRoot.Payload.signed l t.val) (FiniteRoot.PhysicalDigits.probe (signedShape l) t j (signed_room l t)) 0 c.val i.val

theorem actual_language {δ:ℕ} (three:3≤δ) (C e:ℕ) (co:0<C) (exp:0<e):
    ∃T:Files.Word→Bool,PhysicalSmall δ T ∧ AllLarge (δ:=δ) three C e T ∧ DigitClass T:=by
  obtain ⟨T,small,large,power⟩:=original_language three C e co exp
  refine ⟨T,?_,large,power⟩
  intro l occ below w tail input t j c i hi
  let x:=FiniteRoot.PhysicalDigits.linear l below occ
  exact (small x w tail input t j (Fin.cast (signed_degree l).symm c) i hi).trans
    (signed_bit l below occ t j c i hi)
end LiteralFiles.Explicit.Linear.Original
#print axioms LiteralFiles.Explicit.Linear.Original.original_language
#print axioms LiteralFiles.Explicit.Linear.Original.actual_language
end Paper7.OrdinaryMenuPublic
