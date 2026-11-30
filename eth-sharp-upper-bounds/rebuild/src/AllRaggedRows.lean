import ClauseOccurrenceBank
import VariableExternalDirectory
import InternalChainLinks
import FullChainFile

/-! Executable whole row stream: all clause rows, then all equality rows for
each declared variable. Empty equality rows occupy indices as in emittedRows. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
open SharpUpper.Canonical (cpTuple cpInput row)

theorem serial_append (x y : List Word) : serial (x++y) = serial x++serial y := by
  unfold serial SharpUpper.Canonical.serial
  rw [List.flatMap_append]

structure VariableAddress where
  p : LegalClauseBank
  j : Fin p.n

def VariableAddress.source (a : VariableAddress) := pair a.p.source (tally a.j.val)

def VariableAddress.prefix_ (a : VariableAddress) : VariablePrefix :=
  ⟨a.p.n,a.p.k,a.p.rows,a.j.val,a.p.rows.length,a.p.mpos,le_rfl,a.p.nonempty⟩

def VariableAddress.linkData (a : VariableAddress) : ChainBankData := ⟨a.j.val,a.prefix_.external⟩

def VariableAddress.chain (a : VariableAddress) : List (List Word) :=
  chainScopes a.prefix_.external a.linkData.linkBank

theorem compile_variable_chain :
    Computes VariableAddress.source (fun a=>serial (a.chain.map serial)) := by
  let src := VariableAddress.source
  let p := copy src
  have ctx :
      Prints src (fun a=>pair (cpTuple a.p.n a.p.rows.length a.p.k)
        (pair (SharpUpper.Canonical.serial (a.p.rows.map row)) (List.replicate a.p.n false))) :=
    p.first.congr (fun a=>cpInput_row_record_bank a.p.n a.p.k a.p.rows)
  have fields := ctx.first.congr (fun a=>show cpTuple a.p.n a.p.rows.length a.p.k =
    pair (tally a.p.n) (pair (tally a.p.rows.length) (pair (tally a.p.k) [])) from rfl)
  have job := (p.first.both p.second).both fields.second.first
  have ext := job.computes.then_ (external_variable_directory.reindex VariableAddress.prefix_)
  have links := (p.second.computes.both ext).then_
    (prepared_internal_links.reindex VariableAddress.linkData)
  let actual : VariableAddress → ChainJob := fun a=>⟨a.prefix_.external,a.linkData.linkBank,by
    have len : a.linkData.linkBank.length=a.prefix_.external.length-3 := by
      simp [ChainBankData.linkBank,ChainBankData.links,VariableAddress.linkData]
    by_cases hz : a.prefix_.external.length<3
    · left
      apply List.length_eq_zero_iff.mp
      rw [len]
      omega
    · right
      rw [len]
      omega⟩
  exact (ext.both links).then_ (full_chain_file.reindex actual)

def LegalClauseBank.clauseRows (a : LegalClauseBank) : List (List Word) :=
  (List.finRange a.rows.length).map (fun j=>(a.address j).a.keys)

def LegalClauseBank.chainRows (a : LegalClauseBank) : List (List Word) :=
  (List.finRange a.n).flatMap (fun j=>(VariableAddress.mk a j).chain)

def LegalClauseBank.allRows (a : LegalClauseBank) : List (List Word) :=
  a.clauseRows++a.chainRows

theorem physical_all_clause_rows :
    Computes LegalClauseBank.source (fun a=>serial (a.clauseRows.map serial)) := by
  let src := LegalClauseBank.source
  let I := Σ a : LegalClauseBank, Fin a.rows.length
  let bsrc : I → Word := fun z=>pair (src z.1) (tally z.2.val)
  let f : I → ExternalClause := fun z=>(z.1.address z.2).a
  let out : LegalClauseBank → Nat → Word := fun a j=>if h:j<a.rows.length then
    pair (serial (a.address ⟨j,h⟩).a.keys) [] else []
  have cb : Computes bsrc (fun z=>out z.1 z.2.val) := by
    apply ((encoded_external_keys.reindex f).both (constant bsrc []).computes).congr
    rintro ⟨a,⟨j,h⟩⟩
    dsimp only [out]
    rw [dif_pos h]
    rfl
  have loop := collect_rows src (fun a=>a.rows.length) out (fun a=>a.mpos) cb
  let p := copy src
  have root :
      Prints src (fun a=>pair (cpTuple a.n a.rows.length a.k)
        (pair (SharpUpper.Canonical.serial (a.rows.map row)) (List.replicate a.n false))) :=
    p.congr (fun a=>cpInput_row_record_bank a.n a.k a.rows)
  have fields := root.first.congr (fun a=>show cpTuple a.n a.rows.length a.k =
    pair (tally a.n) (pair (tally a.rows.length) (pair (tally a.k) [])) from rfl)
  apply ((p.both fields.second.first).computes.then_ loop).congr
  intro a
  unfold NativeDfsBatch.collected serial SharpUpper.Canonical.serial LegalClauseBank.clauseRows
  simp only [List.flatMap_map]
  rw [←List.map_coe_finRange a.rows.length,List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  dsimp only [out]
  rw [dif_pos j.isLt]
  rfl

theorem physical_all_chain_rows :
    Computes LegalClauseBank.source (fun a=>serial (a.chainRows.map serial)) := by
  let src := LegalClauseBank.source
  let I := Σ a : LegalClauseBank, Fin a.n
  let bsrc : I → Word := fun z=>pair (src z.1) (tally z.2.val)
  let f : I → VariableAddress := fun z=>⟨z.1,z.2⟩
  let out : LegalClauseBank → Nat → Word := fun a j=>if h:j<a.n then
    serial ((VariableAddress.mk a ⟨j,h⟩).chain.map serial) else []
  have cb : Computes bsrc (fun z=>out z.1 z.2.val) := by
    apply (compile_variable_chain.reindex f).congr
    rintro ⟨a,⟨j,h⟩⟩
    dsimp only [out]
    rw [dif_pos h]
    rfl
  have loop := collect_rows src (fun a=>a.n) out (fun a=>a.npos) cb
  let p := copy src
  have root :
      Prints src (fun a=>pair (cpTuple a.n a.rows.length a.k)
        (pair (SharpUpper.Canonical.serial (a.rows.map row)) (List.replicate a.n false))) :=
    p.congr (fun a=>cpInput_row_record_bank a.n a.k a.rows)
  have fields := root.first.congr (fun a=>show cpTuple a.n a.rows.length a.k =
    pair (tally a.n) (pair (tally a.rows.length) (pair (tally a.k) [])) from rfl)
  apply ((p.both fields.first).computes.then_ loop).congr
  intro a
  unfold NativeDfsBatch.collected
  rw [←List.map_coe_finRange a.n,List.flatMap_map]
  unfold LegalClauseBank.chainRows
  generalize List.finRange a.n = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,serial_append,ih]
    dsimp only [out]
    rw [dif_pos j.isLt]

/-- Whole raw ragged source to *both* entire ordered native row portions. -/
theorem physical_all_rows :
    Computes LegalClauseBank.source (fun a=>serial (a.allRows.map serial)) := by
  apply (physical_all_clause_rows.append physical_all_chain_rows).congr
  intro a
  rw [LegalClauseBank.allRows,List.map_append,serial_append]

#print axioms compile_variable_chain
#print axioms physical_all_clause_rows
#print axioms physical_all_chain_rows
#print axioms physical_all_rows
end
end SharpETH.Fixed.Producer
