import RaggedRecordReader

/-! Operational specialization to exact supplied ragged byte layout and
reindexed ready-to-read signed literal, without materializing whole rows. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7.NativeDfsControl.Files
open SharpUpper.Canonical
local notation "cPair" => Paper7.NativeDfsControl.Files.pair
local notation "cTally" => Paper7.NativeDfsControl.Files.tally

structure ClauseAddress where
  n : Nat
  k : Nat
  rows : Rows
  c : Fin rows.length

def ClauseAddress.source (a : ClauseAddress) :=
  cPair (cpInput a.n a.k a.rows) (cTally a.c.val)

theorem cpInput_row_record_bank (n k : Nat) (rows : Rows) :
    cpInput n k rows =
      cPair (cpTuple n rows.length k)
        (cPair (SharpUpper.Canonical.serial (rows.map row)) (List.replicate n false)) := rfl

theorem read_clause_row :
    Computes ClauseAddress.source (fun a=>row (a.rows.get a.c)) := by
  have all := copy ClauseAddress.source
  have ctx :
      Prints ClauseAddress.source (fun a=>
        cPair (cpTuple a.n a.rows.length a.k)
          (cPair (SharpUpper.Canonical.serial (a.rows.map row)) (List.replicate a.n false))) :=
    all.first.congr (fun a=>cpInput_row_record_bank a.n a.k a.rows)
  have prep := ctx.second.first.both all.second
  let f : ClauseAddress → (Σ l : List Paper7.NativeDfsControl.Files.Word, Fin l.length) :=
    fun a=>⟨a.rows.map row,⟨a.c.val,by simpa only [List.length_map] using a.c.isLt⟩⟩
  exact (prep.computes.then_ (read_serial.reindex f)).congr
    (fun a=>by simp [f,List.get_eq_getElem])

structure LiteralAddress where
  p : ClauseAddress
  j : Fin (p.rows.get p.c).length

def LiteralAddress.source (a : LiteralAddress) :=
  cPair a.p.source (cTally a.j.val)

theorem read_literal_pair_row :
    Computes LiteralAddress.source
      (fun a=>signed ((a.p.rows.get a.p.c).get a.j)) := by
  let inp := copy LiteralAddress.source
  have q := inp.first.computes.then_ (read_clause_row.reindex LiteralAddress.p)
  have rowFields : Computes LiteralAddress.source (fun a=>
      cPair (cTally (a.p.rows.get a.p.c).length)
        (SharpUpper.Canonical.serial ((a.p.rows.get a.p.c).map signed))) :=
    q.congr (fun _=>rfl)
  let f : LiteralAddress → (Σ l : List Paper7.NativeDfsControl.Files.Word, Fin l.length) :=
    fun a => ⟨(a.p.rows.get a.p.c).map signed,
      ⟨a.j.val,by simpa only [List.length_map] using a.j.isLt⟩⟩
  exact ((rowFields.second.both inp.second.computes).then_ (read_serial.reindex f)).congr
    (fun a=>by simp [f,List.get_eq_getElem])

theorem read_literal_variable :
    Computes LiteralAddress.source (fun a=>cTally (((a.p.rows.get a.p.c).get a.j)/2)) :=
  (read_literal_pair_row.congr (fun _=>rfl)).first

theorem read_literal_sign :
    Computes LiteralAddress.source (fun a=>[decide (((a.p.rows.get a.p.c).get a.j)%2=1)]) :=
  (read_literal_pair_row.congr (fun _=>rfl)).second

#print axioms read_clause_row
#print axioms read_literal_pair_row
#print axioms read_literal_variable
#print axioms read_literal_sign
end
end SharpETH.Fixed.Producer
