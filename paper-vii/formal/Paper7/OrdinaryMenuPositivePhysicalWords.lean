import Paper7.OrdinaryMenuPositivePhysicalReadout

/-! A single ordinary counting query reads the explicit positive-only physical file at every legal size and address. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.OriginalAllSizes
open NativeDfsControl NativeDfsControl.Files CNFCloning PermissionModulusSchedule
open Explicit FiniteRoot FiniteRoot.PhysicalDigits Layout Boundary.Literal

theorem positive_at {δ:ℕ} (three:3≤δ) {C e:ℕ} {T:Files.Word→Bool}
    (small:Explicit.Positive.Original.SmallCorrect δ T)
    (large:Explicit.Positive.Original.LargeCorrect (δ:=δ) three C e T):
    ∀(n:Physical), (∀v,Fintype.card (Fiber n.p.F v)≤δ)→
      ∀(w tail:Files.Word),PermissionIndexedFile.parse w=some (⟨n.p.n,n.p.F⟩,tail)→
        n.p.n≤C*(w.length+1)^e→PositiveAt T w n:=by
  intro n occ w tail valid names
  by_cases below:lam n.p<minimum δ
  · let x:=FiniteRoot.PhysicalDigits.positive n below occ
    intro t k c i high
    let q:=FiniteRoot.Positive.every x t k (Fin.cast (positive_degree n).symm c) i high
    exact (small q w tail valid).trans (positive_bit n below occ t k c i high)
  · let s:PositiveGrid.Large δ:=⟨n,occ,Nat.le_of_not_gt below⟩
    exact positive_large three s T w
      (Explicit.Positive.Original.all_points three large (PositiveGrid.job three s) w tail valid names)

theorem positive_one_count {δ:ℕ} (three:3≤δ) (C e:ℕ):
    ∃T:Files.Word→Bool,Nonempty (CountingLanguage.OneCount T) ∧
      ∀(n:Physical), (∀v,Fintype.card (Fiber n.p.F v)≤δ)→
        ∀(w tail:Files.Word),PermissionIndexedFile.parse w=some (⟨n.p.n,n.p.F⟩,tail)→
          n.p.n≤C*(w.length+1)^e→PositiveAt T w n:=by
  obtain ⟨T,machine,small,large⟩:=Explicit.Positive.Original.one_all three C e
  exact ⟨T,machine,positive_at three small large⟩

#print axioms positive_at
#print axioms positive_one_count
end Paper7.OrdinaryMenuPublic.LiteralFiles.OriginalAllSizes
