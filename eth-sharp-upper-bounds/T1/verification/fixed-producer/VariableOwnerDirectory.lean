import VariablePrefixCount

/-! A real inverted occurrence directory by variable; emitted ordinals keep
the raw clause order and duplicate signs do not duplicate a clause. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7
open Paper7.NativeDfsControl.Files

private theorem selectEmptyComputes {I : Type} {s a y z : I → Word}
    (test : Computes s a) (yes : Computes s y) (no : Computes s z) :
    Computes s (fun i=>if (a i).length=0 then y i else z i) := by
  let p := copy (fun i=>pair (a i) (pair (y i) (z i)))
  exact (test.both (yes.both no)).then_ (p.first.ifEmpty p.second.first p.second.second).computes

def VariablePrefix.owners (a : VariablePrefix) : List Nat :=
  (List.range a.limit).filter (fun j=>!(a.answerAt j).isEmpty)

def VariablePrefix.ownerWords (a : VariablePrefix) : List Word := a.owners.map tally

def VariablePrefix.ownerChunk (a : VariablePrefix) (j : Nat) : Word :=
  if (a.answerAt j).length=0 then [] else pair (tally j) []

theorem owners_file_exact (a : VariablePrefix) :
    NativeDfsBatch.collected a.ownerChunk a.limit =
      SharpUpper.Canonical.serial a.ownerWords := by
  unfold NativeDfsBatch.collected VariablePrefix.ownerWords VariablePrefix.owners
  generalize List.range a.limit = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases hx : (a.answerAt j).length=0
    · simp [VariablePrefix.ownerChunk,SharpUpper.Canonical.serial,hx,
        show (a.answerAt j).isEmpty=true from List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp hx),ih]
    · have he : (a.answerAt j).isEmpty=false := by
        cases h : (a.answerAt j).isEmpty
        · rfl
        · exact False.elim (hx (List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp h)))
      simp [VariablePrefix.ownerChunk,SharpUpper.Canonical.serial,hx,he,ih,
        show SharpUpper.Canonical.pair (tally j) [] = pair (tally j) [] from rfl]

/-- From unadorned ragged clauses, the emitter builds an ordered, framed
directory of actual clause owners for the queried variable. -/
theorem owner_directory :
    Computes (fun a : VariablePrefix=>pair a.context (tally a.limit))
      (fun a=>SharpUpper.Canonical.serial a.ownerWords) := by
  apply (collect_rows VariablePrefix.context VariablePrefix.limit VariablePrefix.ownerChunk
    (fun a=>a.prefixPositive) ?_).congr owners_file_exact
  let I := Σ a : VariablePrefix, Fin a.limit
  let src : I → Word := fun a=>pair a.1.context (tally a.2.val)
  let p := copy src
  let f : I → ProbeClause := fun a =>
    let j : Fin a.1.rows.length := ⟨a.2.val,a.2.isLt.trans_le a.1.prefixFits⟩
    ⟨⟨a.1.n,a.1.k,a.1.rows,j⟩,a.1.variableId,a.1.rowsNonempty j⟩
  have prep := (p.first.first.both p.second).both p.first.second
  have test := prep.computes.then_ (once_per_clause.reindex f)
  have output := selectEmptyComputes test (constant src []).computes
    ((p.second.both (constant src [])).computes)
  exact output.congr (fun a=>by
    simp only [Function.comp_apply,VariablePrefix.ownerChunk,VariablePrefix.answerAt,
      dif_pos (a.2.isLt.trans_le a.1.prefixFits),f])

structure DirectoryRank where
  p : VariablePrefix
  i : Fin p.owners.length

def DirectoryRank.source (x : DirectoryRank) := pair
    (pair x.p.context (tally x.p.limit)) (tally x.i.val)

/-- Actual ordinal inversion from ragged clauses: compute the per-variable
owner directory on tape, then read its requested framed ordinal. No prepared
array, search oracle, or assumed random-access step. -/
theorem read_owner_by_rank :
    Computes DirectoryRank.source (fun a=>tally (a.p.owners.get a.i)) := by
  let p := copy DirectoryRank.source
  let f : DirectoryRank → (Σ l : List Word, Fin l.length) :=
    fun a=>⟨a.p.ownerWords,⟨a.i.val,by simpa only [VariablePrefix.ownerWords,List.length_map] using a.i.isLt⟩⟩
  have owners := p.first.computes.then_ (owner_directory.reindex DirectoryRank.p)
  exact ((owners.both p.second.computes).then_ (read_serial.reindex f)).congr (fun a=>by
    simp [Function.comp_apply,f,VariablePrefix.ownerWords,List.get_eq_getElem])

#print axioms owners_file_exact
#print axioms owner_directory
#print axioms read_owner_by_rank
end
end SharpETH.Fixed.Producer
