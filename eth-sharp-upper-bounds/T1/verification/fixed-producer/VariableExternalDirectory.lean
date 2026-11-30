import VariableOwnerDirectory
import ExternalClauseKeys

namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files

def VariablePrefix.external (a : VariablePrefix) : List Word :=
  a.owners.map (fun j=>externalKey j a.variableId)

def VariablePrefix.externalChunk (a : VariablePrefix) (j : Nat) : Word :=
  if (a.answerAt j).length=0 then [] else pair (externalKey j a.variableId) []

theorem external_directory_exact (a : VariablePrefix) :
    NativeDfsBatch.collected a.externalChunk a.limit = serial a.external := by
  unfold NativeDfsBatch.collected VariablePrefix.external VariablePrefix.owners
  generalize List.range a.limit = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases hx : (a.answerAt j).length=0
    · simp [VariablePrefix.externalChunk,serial,SharpUpper.Canonical.serial,hx,
        show (a.answerAt j).isEmpty=true from List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp hx),ih]
    · have he : (a.answerAt j).isEmpty=false := by
        cases h : (a.answerAt j).isEmpty
        · rfl
        · exact False.elim (hx (List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp h)))
      simp [VariablePrefix.externalChunk,serial,SharpUpper.Canonical.serial,hx,he,ih,
        show SharpUpper.Canonical.pair (externalKey j a.variableId) [] = pair (externalKey j a.variableId) [] from rfl]

private theorem choose_count_zero {I : Type} {s test yes no : I → Word}
    (t : Computes s test) (y : Computes s yes) (n : Computes s no) :
    Computes s (fun i=>if (test i).length=0 then yes i else no i) := by
  let p := copy (fun i=>pair (test i) (pair (yes i) (no i)))
  exact (t.both (y.both n)).then_ (p.first.ifEmpty p.second.first p.second.second).computes

/-- Actual external key bank for one variable, in the consumed clause order.
A variable absent from all rows produces an empty bank, not invalid padding. -/
theorem external_variable_directory :
    Computes (fun a : VariablePrefix=>pair a.context (tally a.limit))
      (fun a=>serial a.external) := by
  apply (collect_rows VariablePrefix.context VariablePrefix.limit VariablePrefix.externalChunk
    (fun a=>a.prefixPositive) ?_).congr external_directory_exact
  let I := Σ a : VariablePrefix, Fin a.limit
  let src : I → Word := fun a=>pair a.1.context (tally a.2.val)
  let p := copy src
  let f : I → ProbeClause := fun a =>
    let j : Fin a.1.rows.length := ⟨a.2.val,a.2.isLt.trans_le a.1.prefixFits⟩
    ⟨⟨a.1.n,a.1.k,a.1.rows,j⟩,a.1.variableId,a.1.rowsNonempty j⟩
  have prep := (p.first.first.both p.second).both p.first.second
  have test := prep.computes.then_ (once_per_clause.reindex f)
  have written : Prints src (fun a=>pair (externalKey a.2.val a.1.variableId) []) :=
    ((constant src [false]).append (p.second.both p.first.second)).both (constant src [])
  apply (choose_count_zero test (constant src []).computes written.computes).congr
  intro a
  simp only [Function.comp_apply,VariablePrefix.externalChunk,VariablePrefix.answerAt,
    dif_pos (a.2.isLt.trans_le a.1.prefixFits),f]

#print axioms external_directory_exact
#print axioms external_variable_directory
end
end SharpETH.Fixed.Producer
