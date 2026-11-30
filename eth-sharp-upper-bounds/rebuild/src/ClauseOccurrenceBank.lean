import ExternalOccurrenceRecords

namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
open SharpUpper.Canonical (cpInput cpTuple Rows row)
local notation "cPair" => Paper7.NativeDfsControl.Files.pair

structure LegalClauseBank where
  n : Nat
  k : Nat
  rows : Rows
  npos : 0<n
  mpos : 0<rows.length
  nonempty : ∀ j : Fin rows.length, 0<(rows.get j).length
  legal : ∀ (j : Fin rows.length) (c : Nat), c∈rows.get j → c/2<n

def LegalClauseBank.source (a : LegalClauseBank) := cpInput a.n a.k a.rows

def LegalClauseBank.address (a : LegalClauseBank) (j : Fin a.rows.length) : LegalExternalClause :=
  ⟨⟨⟨a.n,a.k,a.rows,j⟩,a.npos,a.nonempty j⟩,a.legal j⟩

def LegalClauseBank.chunk (a : LegalClauseBank) (j : Nat) : Word :=
  if h : j<a.rows.length then
    serial (((a.address ⟨j,h⟩).a.keys).map (fun w=>OccurrenceRecords.pack (j,w)))
  else []

/-- Given the actual original canonical ragged source, produce the complete
first (clause-owner) portion of the occurrence stream in required order.
This includes repeated wire counting in each individual clause, charged
as bounded polynomial ordinary-machine calls. It is NOT the chain suffix. -/
theorem physical_clause_occurrence_bank :
    Computes LegalClauseBank.source (fun a=>NativeDfsBatch.collected a.chunk a.rows.length) := by
  let src := LegalClauseBank.source
  let I := Σ a : LegalClauseBank, Fin a.rows.length
  let bsrc : I → Word := fun z=>cPair (src z.1) (tally z.2.val)
  let f : I → LegalExternalClause := fun z=>z.1.address z.2
  have cb : Computes bsrc (fun z=>z.1.chunk z.2.val) := by
    apply (physical_external_occurrences.reindex f).congr
    rintro ⟨a,⟨j,h⟩⟩
    rw [LegalClauseBank.chunk,dif_pos h]
    rfl
  have outer := collect_rows src (fun a=>a.rows.length) LegalClauseBank.chunk (fun a=>a.mpos) cb
  let p := copy src
  have root :
      Prints src (fun a=>cPair (cpTuple a.n a.rows.length a.k)
        (cPair (SharpUpper.Canonical.serial (a.rows.map row)) (List.replicate a.n false))) :=
    p.congr (fun a=>cpInput_row_record_bank a.n a.k a.rows)
  have fields := root.first.congr (fun a=>show cpTuple a.n a.rows.length a.k =
    cPair (tally a.n) (cPair (tally a.rows.length) (cPair (tally a.k) [])) from rfl)
  exact (p.both fields.second.first).computes.then_ outer

#print axioms physical_clause_occurrence_bank
end
end SharpETH.Fixed.Producer
