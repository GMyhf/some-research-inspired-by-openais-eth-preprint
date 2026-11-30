import Paper7.OrdinaryMenuOriginalPositiveSemantics
import Paper7.OrdinaryMenuPositivePhysicalWords

/-! The total positive high-bit language uses its own physical root in every size range. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.OriginalAllSizes
open NativeDfsControl NativeDfsControl.Files CNFCloning PermissionModulusSchedule
open Explicit FiniteRoot FiniteRoot.PhysicalDigits Layout Boundary.Literal

theorem positive_language {δ:ℕ} (three:3≤δ) (C e:ℕ) (co:0<C) (exp:0<e):
    ∃T:Files.Word→Bool,DigitClass T ∧ ∀(n:Physical), (∀v,Fintype.card (Fiber n.p.F v)≤δ)→
      ∀(w tail:Files.Word),PermissionIndexedFile.parse w=some (⟨n.p.n,n.p.F⟩,tail)→
        n.p.n≤C*(w.length+1)^e→PositiveAt T w n:=by
  obtain ⟨T,small,large,power⟩:=Explicit.Positive.Original.exact_class three C e co exp
  exact ⟨T,power,positive_at three small large⟩

#print axioms positive_language
end Paper7.OrdinaryMenuPublic.LiteralFiles.OriginalAllSizes
