import Paper7.OrdinaryMenuPermissionMatrix

/-! For the real square matrix source, the designated physical bit decides
existence on the unique-or-zero restrictions. One ordinary printer produces
the chronological file and all orders above the original threshold are active. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw.Matrix
open DefinitionalCNF OrdinaryPermissions GlobalParityHamiltonianHard
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes GlobalParityCompleteHost.form

theorem emitted : Prints (Fields.bits∘input) (PermissionRaw.source∘actual) :=
  ordinary.congr (fun p=>congrArg Fields.bits (source p).symm)
theorem chronological : Prints (Fields.bits∘input) (CNFPad.raw∘formula∘actual) :=
  emitted.then_ (PermissionRaw.written.reindex actual)
theorem active (p:Graph) (size_:2^65536≤p.n) : 2≤Chronological.dimension (actual p).d := by
  apply Chronological.active
  rw [order]
  exact size_.trans (Nat.le_add_right _ _)

theorem exact_language : ∃F:Input→ℕ,SharpP F ∧ (∀p:Graph,F (signs p)=cycles p) ∧
    ∀(j:Job)(k:ℕ)(a:Chronological.dimension j.d=k+2)(i:Fin (k+2+1)),
      (reflected j k a).val.testBit i.val=(F j.x).testBit i.val := by
  obtain ⟨F,member,counts⟩:=PermissionRaw.count
  refine ⟨F,member,fun p=>?_,?_⟩
  · rw [←source p]
    exact (counts (actual p)).trans (exact_count p)
  · intro j k a i
    let H:=pairGeometry j.d k a
    have calc_:=H.postedDigits (surface j) (same_incidence j k a) (Fintype.card (Fin (Chronological.shape j.d).n)+H.units) i
    exact calc_.trans (congrArg (fun n:ℕ=>n.testBit i.val) ((actual_count j).trans (counts j).symm))

private theorem bit_of_single {A:Type} [Finite A] (atMost:Nat.card A≤1):
    (Nat.card A).testBit 0=true ↔ Nonempty A:=by
  by_cases live:Nonempty A
  · have pos:0<Nat.card A:=Nat.card_pos_iff.mpr ⟨live,inferInstance⟩
    have one:Nat.card A=1:=by omega
    rw [one]
    exact ⟨fun _=>live,fun _=>by decide⟩
  · have zero:Nat.card A=0:=by
      by_contra h
      exact live (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1
    rw [zero]
    exact ⟨fun bad=>by contradiction,fun yes=>False.elim (live yes)⟩

theorem unique_or_zero (p:Graph) (k:ℕ) (a:Chronological.dimension (actual p).d=k+2) (atMost:cycles p≤1) :
    (reflected (actual p) k a).val.testBit 0=true ↔ Nonempty (Supported (adjacency p)) := by
  have digit: (reflected (actual p) k a).val.testBit 0=(cycles p).testBit 0:=
    posted_digits p k a ⟨0,by omega⟩
  rw [digit]
  exact bit_of_single atMost

#print axioms chronological
#print axioms active
#print axioms exact_language
#print axioms unique_or_zero
end Paper7.OrdinaryMenuDiagonal.PermissionRaw.Matrix
