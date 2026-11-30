import VariablePrefixCount

/-! Produce the external wire keys of one genuine clause, in declared
variable ordinal order, using only its raw tagged input and address. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
open SharpUpper.Canonical (cpInput)
local notation "cPair" => Paper7.NativeDfsControl.Files.pair

structure ExternalClause where
  p : ClauseAddress
  npos : 0<p.n
  nonempty : 0<(p.rows.get p.c).length

def externalKey (owner variableId : Nat) : Word :=
  false::cPair (tally owner) (tally variableId)

noncomputable def ExternalClause.keyChunk (a : ExternalClause) (j : Nat) : Word := by
  classical
  exact if ∃ c∈a.p.rows.get a.p.c,c/2=j then cPair (externalKey a.p.c.val j) [] else []

theorem one_external_row :
    Computes ClauseAddress.source (fun a=>tally a.n) := by
  have ctx :
      Prints ClauseAddress.source (fun a=>cPair (SharpUpper.Canonical.cpTuple a.n a.rows.length a.k)
        (cPair (SharpUpper.Canonical.serial (a.rows.map SharpUpper.Canonical.row))
           (List.replicate a.n false))) :=
    (copy ClauseAddress.source).first.congr (fun a=>cpInput_row_record_bank a.n a.k a.rows)
  have fields := ctx.first.congr (fun a=>show SharpUpper.Canonical.cpTuple a.n a.rows.length a.k =
    cPair (tally a.n) (cPair (tally a.rows.length) (cPair (tally a.k) [])) from rfl)
  exact fields.first.computes

private theorem branch_empty {I : Type} {s a y z : I → Word}
    (test : Computes s a) (yes : Computes s y) (no : Computes s z) :
    Computes s (fun i=>if (a i).length=0 then y i else z i) := by
  let p := copy (fun i=>cPair (a i) (cPair (y i) (z i)))
  exact (test.both (yes.both no)).then_ (p.first.ifEmpty p.second.first p.second.second).computes

theorem external_keys_from_ragged_clause :
    Computes (fun a : ExternalClause=>a.p.source)
      (fun a=>NativeDfsBatch.collected a.keyChunk a.p.n) := by
  let ctx : ExternalClause → Word := fun a=>a.p.source
  let I := Σ a : ExternalClause, Fin a.p.n
  let s : I → Word := fun z=>cPair (ctx z.1) (tally z.2.val)
  let p := copy s
  let probe : I → ProbeClause := fun z=>⟨z.1.p,z.2.val,z.1.nonempty⟩
  have m := p.computes.then_ (once_per_clause.reindex probe)
  have word_ : Prints s (fun z=>cPair (externalKey z.1.p.c.val z.2.val) []) := by
    have k : Prints s (fun z=>cPair (tally z.1.p.c.val) (tally z.2.val)) :=
      p.first.second.both p.second
    have flag := (constant s [false]).append k
    exact flag.both (constant s [])
  have cb : Computes s (fun z=>z.1.keyChunk z.2.val) := by
    apply (branch_empty m (constant s []).computes word_.computes).congr
    classical
    intro z
    let P := ∃ c∈z.1.p.rows.get z.1.p.c,c/2=z.2.val
    change (if (if P then [true] else []).length=0 then []
      else cPair (externalKey z.1.p.c.val z.2.val) []) =
      (if P then cPair (externalKey z.1.p.c.val z.2.val) [] else [])
    by_cases h : P
    · rw [if_pos h,if_pos h]
      rfl
    · rw [if_neg h,if_neg h]
      rfl
  have loop := collect_rows ctx (fun a=>a.p.n) ExternalClause.keyChunk (fun a=>a.npos) cb
  have count := one_external_row.reindex ExternalClause.p
  exact ((copy ctx).computes.both count).then_ loop

#print axioms one_external_row
#print axioms external_keys_from_ragged_clause
end
end SharpETH.Fixed.Producer

