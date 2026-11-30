import Paper7.OrdinaryMenuOriginalLabeledQueries
import Paper7.OrdinaryMenuBareCommonQueries
import Paper7.OrdinaryMenuOriginalLinearPhysical

/-! The one-query upper bound is uniform on all original bare words, orders and active physical layouts, and uses the same counting machine on each of them. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.OriginalAllSizes
open NativeDfsControl NativeDfsControl.Files CNFCloning PermissionModulusSchedule
open Explicit FiniteRoot FiniteRoot.PhysicalDigits Layout Boundary.Literal

private theorem same_layout {l m:Layout} (same:l.p=m.p):l=m:=by
  cases l
  cases m
  cases same
  rfl

open OrdinaryMenuDiagonal
def BareAt (T:Files.Word→Bool):Prop:=∀(z:PermissionRaw.Job)(l:Layout),
  l.p=PermissionRaw.formula z→SignedAt T (PermissionRaw.source z) l

theorem bare_at {T:Files.Word→Bool} (small:FixedSigns.Original.SmallCorrect T)
    (large:∀q:FixedSigns.Query,T (FixedSigns.address_ q)=FixedSigns.answer q):BareAt T:=by
  intro z l hosts
  by_cases below:lam l.p<minimum 3
  · have occ:∀v,Fintype.card (Fiber l.p.F v)≤3:=by
      rw [hosts]
      exact PermissionRaw.occurrences z
    let x:=FiniteRoot.PhysicalDigits.linear l below occ
    intro t k c i high
    let q:=FiniteRoot.Linear.every x t k (Fin.cast (signed_degree l).symm c) i high
    exact (small z q hosts).trans (signed_bit l below occ t k c i high)
  · have raw:minimum 3≤lam (PermissionRaw.formula z):=hosts ▸ Nat.le_of_not_gt below
    let a:FixedSigns.Host:=⟨z,raw⟩
    have exact_:(FixedSigns.root a).l=l:=same_layout ((FixedSigns.root_formula a).trans hosts.symm)
    exact (congrArg (SignedAt T (PermissionRaw.source z)) exact_).mp
      (signed_large (by decide : 3≤3) T (PermissionRaw.source z) (FixedSigns.root a)
        (FixedSigns.Original.all_points large a))

open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem bare_files {T:Files.Word→Bool} (valid:BareAt T):
    (∀(d:ℕ)(s:Chronological.signs d (PhysicalCells.printedK (d+1)))(l:Layout),
      l.p=PermissionRaw.formula (PermissionRaw.ofSigns d s)→SignedAt T (PermissionRaw.full d s).data l) ∧
    ∀(d:ℕ)(x:Input)(size_:x.1=OrdinaryMenuPermissionShape.length_ (d+1))(l:Layout),
      l.p=PermissionRaw.formula (PermissionRaw.ofInput d x size_)→SignedAt T (Fields.bits x) l := by
  constructor
  · intro d s l given
    have name:PermissionRaw.source (PermissionRaw.ofSigns d s)=(PermissionRaw.full d s).data:=Fields.bits_word _
    exact (congrArg (fun w=>SignedAt T w l) name).mp (valid (PermissionRaw.ofSigns d s) l given)
  · intro d x size_ l given
    exact valid (PermissionRaw.ofInput d x size_) l given

theorem one_count_all_words : ∃T:Files.Word→Bool,Nonempty (CountingLanguage.OneCount T) ∧
    (∀(d:ℕ)(s:Chronological.signs d (PhysicalCells.printedK (d+1)))(l:Layout),
      l.p=PermissionRaw.formula (PermissionRaw.ofSigns d s)→SignedAt T (PermissionRaw.full d s).data l) ∧
    ∀(d:ℕ)(x:Input)(size_:x.1=OrdinaryMenuPermissionShape.length_ (d+1))(l:Layout),
      l.p=PermissionRaw.formula (PermissionRaw.ofInput d x size_)→SignedAt T (Fields.bits x) l := by
  obtain ⟨T,machine,small,large⟩:=FixedSigns.Original.one_all
  exact ⟨T,machine,bare_files (bare_at small large)⟩

theorem fixed_host_one_count : ∃T:Files.Word→Bool,Nonempty (CountingLanguage.OneCount T) ∧ BareAt T ∧
    ∀(j z:PermissionRaw.Job),j.d=z.d→∀(l m:Layout),l.p=PermissionRaw.formula j→m.p=PermissionRaw.formula z→
      PermissionRaw.wireBank l=PermissionRaw.wireBank m ∧
      Shape.wires l.p=Shape.wires m.p ∧ Shape.forcedWord l.p=Shape.forcedWord m.p ∧ signedShape l=signedShape m:=by
  obtain ⟨T,machine,small,large⟩:=FixedSigns.Original.one_all
  refine ⟨T,machine,bare_at small large,?_⟩
  intro j z order l m left right
  have common:=PermissionRaw.PublicQueries.seats j z order l m left right
  exact ⟨common.1,common.2.1,common.2.2,PermissionRaw.PublicQueries.address_shape j z order l m left right⟩

#print axioms fixed_host_one_count
#print axioms bare_at
#print axioms bare_files
#print axioms one_count_all_words
end Paper7.OrdinaryMenuPublic.LiteralFiles.OriginalAllSizes
