import Paper7.OrdinaryMenuOriginalBareSemantics
import Paper7.OrdinaryMenuBarePhysicalWords

/-! The bare language reads the physical source itself at every order. The same ordinary oracle machine handles the complete permission cube and every raw word of the original size. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.OriginalAllSizes
open NativeDfsControl NativeDfsControl.Files CNFCloning PermissionModulusSchedule
open Explicit FiniteRoot FiniteRoot.PhysicalDigits Layout Boundary.Literal

open OrdinaryMenuDiagonal
theorem bare_language:∃T:Files.Word→Bool,DigitClass T ∧ ∀(z:PermissionRaw.Job)(l:Layout),
    l.p=PermissionRaw.formula z→SignedAt T (PermissionRaw.source z) l:=by
  obtain ⟨T,small,large,power⟩:=FixedSigns.Original.exact_class
  exact ⟨T,power,bare_at small large⟩

open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem all_bare_words : ∃T:Files.Word→Bool,DigitClass T ∧
    (∀(d:ℕ)(s:Chronological.signs d (PhysicalCells.printedK (d+1)))(l:Layout),
      l.p=PermissionRaw.formula (PermissionRaw.ofSigns d s)→SignedAt T (PermissionRaw.full d s).data l) ∧
    ∀(d:ℕ)(x:Input)(size_:x.1=OrdinaryMenuPermissionShape.length_ (d+1))(l:Layout),
      l.p=PermissionRaw.formula (PermissionRaw.ofInput d x size_)→SignedAt T (Fields.bits x) l := by
  obtain ⟨T,machine,all⟩:=bare_language
  exact ⟨T,machine,bare_files all⟩

#print axioms bare_language
#print axioms all_bare_words
end Paper7.OrdinaryMenuPublic.LiteralFiles.OriginalAllSizes
