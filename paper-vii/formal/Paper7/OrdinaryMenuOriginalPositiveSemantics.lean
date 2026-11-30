import Paper7.OrdinaryMenuPositiveNamedQueries
import Paper7.OrdinaryMenuOriginalBoundaryClass
import Paper7.OrdinaryMenuSmallPhysicalDigits

/-! Every legal small physical point and each literal large-root address of the positive layout have the same byte-language and counting machine. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic
open NativeDfsControl NativeDfsControl.Files PermissionModulusSchedule
namespace LiteralFiles.Explicit
namespace Positive.Original
def AllSmall (δ:ℕ) (T:Files.Word→Bool):Prop:=
  ∀(x:FiniteRoot.Positive.Sources δ (Layout.minimum δ)) (w tail:Files.Word),
    let p:=FiniteRoot.Positive.name x
    PermissionIndexedFile.parse w=some (⟨p.n,p.F⟩,tail)→
    ∀(t:(FiniteRoot.Positive.shape x).Node) (j:Fin ((FiniteRoot.Positive.shape x).many t))
      (c:Fin (degree (FiniteRoot.Positive.shape x).s)) (i:Fin ((FiniteRoot.Positive.shape x).width t))
      (elig:(FiniteRoot.Positive.shape x).cut ≤ i.val),
      T (address w (tally t.val.val) (tally j.val) (tally c.val) (tally i.val))=
        (FiniteRoot.Positive.ask (FiniteRoot.Positive.every x t j c i elig)).answer

theorem all_digits {δ:ℕ} (three:3≤δ) (C e:ℕ) (co:0<C) (exp:0<e):
    ∃T:Files.Word→Bool,AllSmall δ T ∧ LargeCorrect (δ:=δ) three C e T ∧ DigitClass T:=by
  obtain ⟨T,sm,lg,power⟩:=exact_class three C e co exp
  refine ⟨T,?_,lg,power⟩
  intro x w tail _ input t j c i h
  exact sm (FiniteRoot.Positive.every x t j c i h) w tail input
open Layout Boundary.Literal.Original
def AllLarge {δ:ℕ} (three:3≤δ) (C e:ℕ) (T:Files.Word→Bool):Prop:=
  ∀(j:RootJob δ)(w tail:Files.Word),PermissionIndexedFile.parse w=some (⟨j.l.p.n,j.l.p.F⟩,tail)→
    j.l.p.n≤C*(w.length+1)^e→∀(t:(Boundary.Literal.Original.grid three j).z.points)(q:Fin ((Boundary.Literal.Original.grid three j).count t))
      (c:Fin (degree j.l.scale))(i:Fin ((Boundary.Literal.Original.grid three j).w t)),j.l.M/(4*2^j.l.a) ≤ i.val →
    T (address w (tally t.val.val) (tally q.val) (tally c.val) (tally i.val))=numerical three j t q c i
theorem original_language {δ:ℕ} (three:3≤δ) (C e:ℕ) (co:0<C) (exp:0<e):
    ∃T:Files.Word→Bool,AllSmall δ T ∧ AllLarge (δ:=δ) three C e T ∧ DigitClass T:=by
  obtain ⟨T,small,large,power⟩:=all_digits three C e co exp
  exact ⟨T,small,all_points three large,power⟩
end Positive.Original
end LiteralFiles.Explicit
open NativeDfsControl NativeDfsControl.Files PermissionModulusSchedule CNFCloning
open LiteralFiles LiteralFiles.Explicit LiteralFiles.FiniteRoot.PhysicalDigits
namespace LiteralFiles.Explicit.Positive.Original
open Boundary.Literal

def PhysicalSmall (δ:ℕ) (T:Files.Word→Bool):Prop:=∀(n:Physical),
  (∀v,Fintype.card (Fiber n.p.F v)≤δ)→lam n.p<Layout.minimum δ→
  ∀(w tail:Files.Word),PermissionIndexedFile.parse w=some (⟨n.p.n,n.p.F⟩,tail)→
  ∀(t:(positiveShape n).Node)(j:Fin ((positiveShape n).many t))(c:Fin (degree n.obj.v))
    (i:Fin ((positiveShape n).width t)),(n.obj.m / (4*2^ar n.p)) ≤ i.val→
    T (address w (tally t.val.val) (tally j.val) (tally c.val) (tally i.val))=
      FiniteRoot.Payload.digit (FiniteRoot.Payload.positive (positiveAt n t))
        (FiniteRoot.PhysicalDigits.probe (positiveShape n) t j (positive_room n t)) 0 c.val i.val

theorem actual_language {δ:ℕ} (three:3≤δ) (C e:ℕ) (co:0<C) (exp:0<e):
    ∃T:Files.Word→Bool,PhysicalSmall δ T ∧ AllLarge (δ:=δ) three C e T ∧ DigitClass T:=by
  obtain ⟨T,small,large,power⟩:=original_language three C e co exp
  refine ⟨T,?_,large,power⟩
  intro n occ below w tail input t j c i hi
  let x:=FiniteRoot.PhysicalDigits.positive n below occ
  exact (small x w tail input t j (Fin.cast (positive_degree n).symm c) i hi).trans
    (positive_bit n below occ t j c i hi)
end LiteralFiles.Explicit.Positive.Original
#print axioms LiteralFiles.Explicit.Positive.Original.original_language
#print axioms LiteralFiles.Explicit.Positive.Original.actual_language
end Paper7.OrdinaryMenuPublic
