import Paper7.OrdinaryMenuPaddedLiteralIso
import Paper7.OrdinaryMenuPublicChart

/-! The source of each sign is the actual chronological input list.
Changing the old signs preserves the graph and geometry, including
the numbered endpoints of every old incidence port. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.LiteralPorts
open DefinitionalCNF OrdinaryMenuThreshold CNFCloning OrdinaryPermissions SourceFormula SourceSeats
open NativeNetwork SourceHost NativeRename OrdinaryMenuPermission OrdinaryMenuPublic
open scoped Classical
variable {X R : Type} [Fintype X] [CommRing R] {k a r h : ℕ} (S F : CNF X) (sg : Fin k→Bool)

omit [Fintype X] in
private theorem at_ordinal (p : Position S) (q : Position F)
    (row : p.1.val=q.1.val) (slot : p.2.val=q.2.val) :
    readSign S F p=F[q.1][q.2].2 := by
  unfold readSign
  rw [row,slot]
  simp [q.1.isLt]

omit [Fintype X] in
private theorem same_ordinal (eq_ : incidences S=incidences F) (p : Position S) :
    ∃q : Position F,p.1.val=q.1.val ∧ p.2.val=q.2.val := by
  have rows_ : S.length=F.length := by simpa [incidences] using congrArg List.length eq_
  let c : Fin F.length := ⟨p.1.val,rows_ ▸ p.1.isLt⟩
  have old := List.getElem_of_eq eq_ (i:=p.1.val) (by simp [incidences])
  have same : S[p.1].map Prod.fst=F[c].map Prod.fst := by
    simpa only [incidences,List.getElem_map] using old
  have bound : S[p.1].length=F[c].length := by simpa only [List.length_map] using congrArg List.length same
  exact ⟨⟨c,⟨p.2.val,p.2.isLt.trans_le bound.le⟩⟩,rfl,rfl⟩

theorem signs_from_file (eq_ : incidences S=incidences F) :
    readSign (host S sg) (host F sg) = extend S sg (readSign S F) := by
  funext u
  obtain ⟨p|j,rfl⟩:=(positions S sg).surjective u
  · rw [old,extend_old]
    obtain ⟨q,hr,hs⟩:=same_ordinal S F eq_ p
    rw [at_ordinal (host S sg) (host F sg) (occurrence S sg p) (occurrence F sg q) hr hs,
      at_ordinal S F p q hr hs]
    exact congrArg Prod.snd (old_literal F sg q)
  · rw [fresh,extend_new]
    have lengths : S.length=F.length := by simpa [incidences] using congrArg List.length eq_
    rw [at_ordinal (host S sg) (host F sg) (singleton S sg j) (singleton F sg j)
      (congrArg (·+j.val) lengths) rfl]
    exact congrArg Prod.snd (new_literal F sg j)

variable (l : Nodes S→Word a r) (c : Position S→Word a r) (nm : Fin k≃Additional (h:=h) S l c)
local notation "pol" => fixed S l c nm
abbrev literal := subdivide (sideOwner (host S pol)) (OrdinaryMenuPermission.signed (A:=R) (host S pol) (host F pol))

private def readValues {Y : Type} [Fintype Y] (H : CNF Y) {N : Net R}
    (z w : FixedClause.Signs H) (eq_ : z=w) (iso : Iso N (valued H z)) : Iso N (valued H w) where
  edges := iso.edges
  rows := iso.rows
  cols := iso.cols
  left := iso.left
  right := iso.right
  rowEval := by subst w; exact iso.rowEval
  colEval := by subst w; exact iso.colEval

def actual (eq_ : incidences S=incidences F) :
    Iso (OrdinaryMenu.graph (h:=h) (sideOwner S) l c (OrdinaryMenuPermission.signed (A:=R) S F))
      (literal (R:=R) S F l c nm) :=
  readValues (host S pol) _ _ (signs_from_file S F pol eq_).symm (marked S (readSign S F) l c nm)

theorem actual_old_wire (eq_ : incidences S=incidences F) (p : Position S) (b : Bool) :
    (actual (R:=R) S F l c nm eq_).edges (.inl (.inl (p,b)))=(occurrence S pol p,b) :=
  marked_old_wire S (readSign S F) l c nm p b

theorem actual_old_clause (eq_ : incidences S=incidences F) (i : Fin S.length) :
    (actual (R:=R) S F l c nm eq_).rows (.inl (.inl (.inr i)))=.inr (clause S pol i) :=
  marked_old_clause S (readSign S F) l c nm i

end Paper7.OrdinaryMenuCore.Padded.LiteralPorts
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralPorts.signs_from_file
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralPorts.actual
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralPorts.actual_old_wire
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralPorts.actual_old_clause
